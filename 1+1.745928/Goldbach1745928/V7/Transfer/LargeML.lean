import Goldbach1745928.V7.Transfer.LargeML5
import Goldbach1745928.V7.Transfer.LargeML2
import Goldbach1745928.V7.Transfer.LargeML1
import Goldbach1745928.V7.Transfer.DistSmallExpand

/-!
# V7 §3.8: Lichtman Proposition 5.2 for one medium cell

`α = cutAF lo hi (facAF z₀(N) Y f)` is `λ_f` times a rough sequence satisfying
Siegel–Walfisz (`roughSeq_SW`), at scale `U = 2^r/2 ∈ [N^{3δ}, N^{1/3+δ/4}]`; the moduli
are regrouped at `u = log U / log N` and the sum is split into dyadic pieces.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.V7.Lichtman Filter

theorem medium_cell_proved (h52 : Lichtman.LichtmanProp52) {B δ ε₀ M A : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) (_hε₀ : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (P : Piece),
      (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) → (P.cells.length : ℝ) ≤ M → |P.coef| ≤ M →
      P.Legal δ ε₀ N Q → ∀ (f : SlotKind × ℕ) (Y lo hi : ℕ), IsMed N δ f →
      ∀ β : ArithmeticFunction ℝ, (∀ m, |β m| ≤ 1) →
      (∀ a m, cutAF lo hi (facAF (Lichtman.z0 N) Y f) a ≠ 0 → β m ≠ 0 →
        (N : ℝ) / Real.log N ^ B ≤ (a * m : ℕ) ∧ a * m < N) →
      |wErr N Q (P.coeff N) (cutAF lo hi (facAF (Lichtman.z0 N) Y f) * β)| ≤
        (N : ℝ) / Real.log N ^ A := by
  obtain ⟨ε₁, hε₁, H⟩ := h52
  set ε : ℝ := min (δ / 100) (ε₁ / 2) with hεdef
  have hε : 0 < ε := lt_min (by linarith) (by linarith)
  have hεδ : ε ≤ δ / 100 := min_le_left _ _
  have hεε : ε < ε₁ := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨B', Ksw, Xsw, hSW⟩ := roughSeq_SW hδ
  set A' : ℝ := |A| + 6 with hA'
  have hA'0 : 0 < A' := by positivity
  obtain ⟨C, X₀, hC⟩ := H ε hε hεε 1 le_rfl B' Ksw A' hA'0
  have hH : Prop52SpecB ε A' C X₀ B' Ksw := fun x hx => hC x hx
  set G : ℝ := ((⌊M⌋₊).factorial : ℝ) with hG
  set K₀ : ℝ := 81 * |M| * G ^ 3 * (|C| * 2 ^ A') with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_small_facts (κ := 4 * δ) (by linarith) hB hδ (by linarith) hδ1 hε hεδ
      X₀ K₀).and (ev_z0_mono.and (eventually_ge_atTop ⌈Xsw⌉₊)))
  refine ⟨N₀, fun N hN _ Q P hQ hl hc hP f Y lo hi hmed β hβ hprod => ?_⟩
  obtain ⟨⟨h2N, hKlog, hlog2, -, -, fLBN, fLB, fX, -⟩, fz, hNsw⟩ := hN₀ N hN
  obtain ⟨hU3, hUhi⟩ := hmed
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hlogpos : 0 < Real.log N := Real.log_pos hN1
  have hLlog1 : 1 ≤ Real.log N := by linarith
  have h3δ1 : (1 : ℝ) ≤ (N : ℝ) ^ (3 * δ) := Real.one_le_rpow hN1.le (by linarith)
  have hr : 1 ≤ f.2 := by
    by_contra h
    have h0 : f.2 = 0 := by omega
    have : (2 : ℝ) ^ f.2 / 2 = 1 / 2 := by rw [h0]; norm_num
    linarith
  set U : ℝ := (2 : ℝ) ^ f.2 / 2 with hU
  have hUpos : 0 < U := by positivity
  have h2rN : (2 : ℝ) ^ f.2 ≤ N := hUhi.trans
    ((Real.rpow_le_rpow_of_exponent_le hN1.le (show 1 / 3 + δ / 4 ≤ (1 : ℝ) by linarith)).trans
      (by rw [Real.rpow_one]))
  have hUN : U ≤ N := by rw [hU]; linarith [show (0 : ℝ) < 2 ^ f.2 by positivity]
  have hu1 : 3 * δ ≤ Real.log U / Real.log N := by
    rw [le_div_iff₀ hlogpos, ← Real.log_rpow hN0]
    exact Real.log_le_log (by positivity) hU3
  have hu2 : Real.log U / Real.log N ≤ 1 / 3 + δ / 4 := by
    rw [div_le_iff₀ hlogpos, ← Real.log_rpow hN0]
    exact Real.log_le_log hUpos (by rw [hU]; linarith [show (0 : ℝ) < 2 ^ f.2 by positivity])
  obtain ⟨la, lb, lc, hperm, hfb, hcoeff⟩ := P.regroup hP hu1 hu2
  have hsum0 : ∀ l : List (Option Cell), 0 ≤ (l.map (itemExp N P)).sum := fun l =>
    List.sum_nonneg fun e he => by
      obtain ⟨o, _, rfl⟩ := List.mem_map.mp he
      exact itemExp_nonneg N hP.eps_pos o
  have hfa := hfb.first
  have hfs := hfb.second
  have hsa : (la.map (itemExp N P)).sum ≤ 1 := by linarith
  have hsb : (lb.map (itemExp N P)).sum ≤ 1 := by linarith [hsum0 lc]
  have hsc : (lc.map (itemExp N P)).sum ≤ 1 := by linarith [hsum0 lb]
  have hgN : ∀ l : List (Option Cell), (l.map (itemExp N P)).sum ≤ 1 →
      ∀ q, grp N P l q ≠ 0 → 1 ≤ q ∧ q ≤ N := by
    intro l hl1 q hq
    obtain ⟨h1, h2, _⟩ := grp_supp h2N hP l hq
    refine ⟨h1, ?_⟩
    have : (q : ℝ) ≤ N := h2.trans
      ((Real.rpow_le_rpow_of_exponent_le hN1.le hl1).trans (by rw [Real.rpow_one]))
    exact_mod_cast this
  set L := Nat.log 2 N + 1 with hL
  have hNL : N ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by norm_num) N).le
  have hQN : Q ≤ (2 ^ L) ^ 3 := by
    have : (Q : ℝ) ≤ N := hQ.trans
      ((Real.rpow_le_rpow_of_exponent_le hN1.le (show (3 / 5 : ℝ) ≤ 1 by norm_num)).trans
        (by rw [Real.rpow_one]))
    have hQN' : Q ≤ N := by exact_mod_cast this
    exact hQN'.trans (hNL.trans (Nat.le_self_pow (by norm_num) _))
  rw [wErr_cell_expand hcoeff hP.supp hNL hQN (hgN la hsa) (hgN lb hsb) (hgN lc hsc)
    (fun a ha => cut_facAF_supp ha) (fun a m ha hm => (hprod a m ha hm).2), abs_mul]
  have hXsw : Xsw ≤ N := (Nat.le_ceil Xsw).trans (by exact_mod_cast hNsw)
  have hSW' : SiegelWalfiszAt (cellSeq (z0 N) lo hi Y f) U B' Ksw :=
    hSW N hXsw U hU3 hUN (cellLo lo f) (cellHi hi Y f) f.1
  have hpiece := fun r₁ r₂ r₃ r₄ => mpiece_le (by linarith : 0 < δ) (by linarith) hε hεδ hA'0
    hH h2N fLB fLBN fX fz (cutAF lo hi (facAF (z0 N) Y f)) (cellSeq (z0 N) lo hi Y f)
    (facLam_pos hr).le (cellSeq_eq (z0 N) lo hi Y hr) (cellSeq_norm_le (z0 N) lo hi Y f)
    (fun n hn => cellSeq_rough hn) hSW' (truncAF N β) (truncAF_abs_le hβ)
    (fun a m ha hm => hprod a m ha (truncAF_ne_zero hm)) hU3 hUhi hP hperm hfb r₁ r₂ r₃ r₄
  have hsum := abs_sum4_le (s := range (L + 1)) (fun a b' c d => hpiece a b' c d)
  rw [Finset.card_range] at hsum
  have hGle : (P.cells.length.factorial : ℝ) ≤ G := by
    have : P.cells.length ≤ ⌊M⌋₊ := Nat.le_floor hl
    rw [hG]; exact_mod_cast Nat.factorial_le this
  have hLlog : ((L + 1 : ℕ) : ℝ) ≤ 3 * Real.log N := natLog_add_two_le hlog2
  have hlam := facLam_le h2rN hLlog1
  have hbase : 0 ≤ |C| * 2 ^ A' * ((N : ℝ) / Real.log N ^ A') := by positivity
  calc |P.coef| * |∑ r₁ ∈ range (L + 1), ∑ r₂ ∈ range (L + 1), ∑ r₃ ∈ range (L + 1),
        ∑ r₄ ∈ range (L + 1), mpiece N f.2 (cutAF lo hi (facAF (z0 N) Y f)) (truncAF N β)
          (grp N P la) (grp N P lb) (grp N P lc) r₁ r₂ r₃ r₄|
      ≤ |M| * (((L + 1 : ℕ) : ℝ) ^ 4 * ((P.cells.length.factorial : ℝ) ^ 3 * facLam f *
          (|C| * 2 ^ A' * ((N : ℝ) / Real.log N ^ A')))) :=
        mul_le_mul (hc.trans (le_abs_self M)) hsum (abs_nonneg _) (abs_nonneg _)
    _ ≤ |M| * ((3 * Real.log N) ^ 4 * (G ^ 3 * Real.log N *
          (|C| * 2 ^ A' * ((N : ℝ) / Real.log N ^ A')))) := by
        have := (facLam_pos hr).le
        gcongr
    _ = K₀ * Real.log N ^ 5 * ((N : ℝ) / Real.log N ^ (|A| + 6)) := by
        rw [hK₀, hA']; ring
    _ ≤ (N : ℝ) / Real.log N ^ A := absorb6 hLlog1 hN0.le hKlog

end Goldbach1745928.V7.Transfer
