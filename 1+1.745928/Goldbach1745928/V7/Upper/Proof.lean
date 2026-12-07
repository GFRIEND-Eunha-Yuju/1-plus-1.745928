import Goldbach1745928.V7.Upper.Boxes
import Goldbach1745928.V7.Upper.Caps
import Goldbach1745928.V7.Upper.BoxDefs
import Goldbach1745928.V7.Upper.Box
import Goldbach1745928.V7.Upper.Num.UFinal
import Goldbach1745928.V7.Upper.G4Cert.G4MainGain

/-!
# V7 §4: `MarkedTransfer → FourMarkUpper` (skeleton)

Proof plan (V7 §4, numbers from §7):
1. `fourMarkUpper_of_productBoxUpper` (Boxes.lean, proved): closed regions
   follow from closed product boxes by outer covers.
2. `productBoxUpper_mono` (proved): a bound `c ≤ K` on boxes gives `K`.
3. `productBoxUpper_of_transfer` (proved in Box*.lean by yerin2): on every product box the
   normalized count is at most `U_* - G₄`, using the exact four-level Buchstab
   expansion (`Buchstab.three_mark_expansion`), `MarkedTransfer` for each term,
   the identities (B) (`SieveCalculus.scaled_profile_integral`) and the tail
   bound (`SieveCalculus.profile_difference_tail`).
4. `uStar_sub_g4_le`: the directed numerical enclosure of `U_* - G₄` from the kernel-checked
   certificates `Num.uStar_le` (U cells, `UCert/`) and `Num.g4main_gain` (G₄ cells, `G4Cert/`)
   (replaces the transcripts `base.py` and `four_endpoint.py`).
5. `four_mark_endpoint_lt_refinedK` (RefinedBound.lean, proved): `U_* - G₄ < K`.
-/

open Finset MeasureTheory Set

namespace Goldbach1745928.V7.Upper

open Transfer

/-! ## Open steps -/

/-- Existence of the normalized linear sieve functions, needed to
instantiate `MarkedTransfer`. -/
theorem sieveProfiles_exist : ∃ F f : ℝ → ℝ, SieveProfiles F f :=
  Sieve.sieveProfiles_exist

/-- The numerical step of V7 §4/§7 for the normalized profiles: a valid boxed
fourth mark whose gain, subtracted from (U), beats the transcript value
`base4800 - four1000` (only the difference is consumed below). True values:
`U_* = 6.8078275`, pointwise-optimal `G₄ = 0.0405`; slack `0.0154`. -/
theorem uStar_sub_g4_le :
    ∃ g : FourthMark, g.Valid ∧ g.Boxed ∧
      UStar Sieve.vF Sieve.vf - G4Gain Sieve.vF g ≤
        287597313627080056845369 / 42220962575000000000000 - 14492987501 / 500000000000 := by
  obtain ⟨g, h1, h2, h3⟩ := Num.g4main_gain
  refine ⟨g, h1, h2, ?_⟩
  have hU := Num.uStar_le
  norm_num at hU h3 ⊢
  linarith

/-- The body of the proof of Proposition `prop:upper` on one closed product
box: sifting `N - m` to `N^{ρ'}`, the exact Buchstab expansion through three
marks with the four one-sided transfers, the comparison with the reference
cap `Θ` by (B), the fourth-mark expansion on `C₄`, and the tail estimate. -/
theorem productBoxUpper_of_transfer (hT : MarkedTransfer) {F f : ℝ → ℝ}
    (hF : SieveProfiles F f) {g : FourthMark} (hg : g.Valid) (hb : g.Boxed) :
    ProductBoxUpper (max (UStar F f - G4Gain F g) 0) :=
  productBoxUpper_of_transfer_proved hT hF hg hb

/-! ## Assembly -/

theorem simplexMass_box_nonneg {d : ℕ} {a b : Fin (d + 1) → ℝ} (ha : ∀ i, 0 < a i) :
    0 ≤ simplexMass d (Set.Icc a b) := by
  set κ := Finset.univ.inf' Finset.univ_nonempty a with hκ
  have hκpos : 0 < κ := by
    rw [hκ]; exact (Finset.lt_inf'_iff _).2 fun i _ => ha i
  have hsub : Set.Icc a b ⊆ posRegion d κ := fun x hx i =>
    (Finset.inf'_le _ (Finset.mem_univ i)).trans (hx.1 i)
  rw [simplexMass_eq_massMeasure hκpos measurableSet_Icc hsub]
  exact ENNReal.toReal_nonneg

theorem productBoxUpper_mono {c c' : ℝ} (hcc : c ≤ c') (h : ProductBoxUpper c) :
    ProductBoxUpper c' := by
  intro d hd a b ha ε hε
  obtain ⟨n, hn⟩ := h d hd a b ha ε hε
  refine ⟨n, fun N hN he => (hn N hN he).trans ?_⟩
  have := mul_le_mul_of_nonneg_right hcc (simplexMass_box_nonneg (b := b) ha)
  linarith

/-- **V7 §4**: the marked transfer lemma implies Proposition `prop:upper`. -/
theorem fourMarkUpper_of_transfer (hT : MarkedTransfer) : FourMarkUpper := by
  obtain ⟨g, hg, hb, hG⟩ := uStar_sub_g4_le
  apply fourMarkUpper_of_productBoxUpper
  refine productBoxUpper_mono ?_ (productBoxUpper_of_transfer hT Sieve.sieveProfiles_vF_vf hg hb)
  have hK := four_mark_endpoint_lt_refinedK
  exact max_le (by linarith) (by norm_num [refinedK])

end Goldbach1745928.V7.Upper
