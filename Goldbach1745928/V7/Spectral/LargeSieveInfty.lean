import Goldbach1745928.V7.Spectral.Geometry
import Goldbach1745928.V7.Spectral.Kloosterman

/-!
# Kloosterman sums at the cusp `∞` of `Γ₀(q)` (owner: spec1)

For `σ_𝔞 = σ_𝔟 = 1`: the moduli are the positive multiples `c` of `q`, and the double coset
representatives with lower-left entry `c` are the pairs `(a, d)`, `0 ≤ a, d < c`,
`ad ≡ 1 (mod c)`.  Hence `S_{∞∞}(m,n;c)` is the classical Kloosterman sum.
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral

/-- The integer matrix `(a b; c d)` with `ad - bc = 1` as an element of `SL₂(ℝ)`. -/
def intSL (a b c d : ℤ) (h : a * d - b * c = 1) : SL2R :=
  ⟨!![(a : ℝ), b; c, d], by
    rw [Matrix.det_fin_two_of]; exact_mod_cast h⟩

lemma ent_intSL (a b c d : ℤ) (h : a * d - b * c = 1) :
    ent (intSL a b c d h) 0 0 = a ∧ ent (intSL a b c d h) 0 1 = b ∧
    ent (intSL a b c d h) 1 0 = c ∧ ent (intSL a b c d h) 1 1 = d := by
  simp [ent, intSL]

lemma inGamma0_intSL (q : ℕ) (a b c d : ℤ) (h : a * d - b * c = 1) (hq : (q : ℤ) ∣ c) :
    InGamma0 q (intSL a b c d h) := by
  refine ⟨!![a, b; c, d], fun i j => ?_, by simpa using hq⟩
  fin_cases i <;> fin_cases j <;> simp [ent, intSL]

lemma ent_one_conj (h : SL2R) (i j : Fin 2) : ent ((1 : SL2R)⁻¹ * h * 1) i j = ent h i j := by
  simp

/-- Moduli at `∞`: positive multiples of `q`. -/
lemma mem_modulusSet_one {q : ℕ} {γ : ℝ} :
    γ ∈ modulusSet q 1 1 ↔ ∃ c : ℕ, 0 < c ∧ q ∣ c ∧ γ = c := by
  constructor
  · rintro ⟨hγ, h, ⟨M, hM, hq⟩, he⟩
    rw [ent_one_conj, hM] at he
    have hpos : 0 < M 1 0 := by exact_mod_cast he ▸ hγ
    refine ⟨(M 1 0).toNat, by omega, ?_, ?_⟩
    · exact Int.natCast_dvd_natCast.mp (by rwa [Int.toNat_of_nonneg hpos.le])
    · rw [← he]; exact_mod_cast (Int.toNat_of_nonneg hpos.le).symm
  · rintro ⟨c, hc, hq, rfl⟩
    refine ⟨by exact_mod_cast hc, intSL 1 0 c 1 (by ring),
      inGamma0_intSL q 1 0 c 1 _ (Int.natCast_dvd_natCast.mpr hq), ?_⟩
    rw [ent_one_conj]; exact (ent_intSL 1 0 c 1 _).2.2.1

/-- Classical double coset representatives at `∞`: `(a, d) ∈ [0,c)²` with `ad ≡ 1 (mod c)`. -/
def infReps (c : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range c ×ˢ Finset.range c).filter (fun p => p.1 * p.2 % c = 1 % c)

/-- Double coset representatives at `∞` with modulus `c`, `q ∣ c`. -/
lemma doubleCosetReps_one {q c : ℕ} (hq : q ∣ c) :
    doubleCosetReps q 1 1 c =
      ((infReps c).image (fun p => ((p.1 : ℝ), (p.2 : ℝ))) : Set (ℝ × ℝ)) := by
  ext ⟨x, y⟩
  simp only [doubleCosetReps, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image,
    Finset.mem_coe, infReps, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Prod.mk.injEq, ent_one_conj]
  constructor
  · rintro ⟨hx0, hxc, hy0, hyc, h, ⟨M, hM, -⟩, he, ha, hd⟩
    rw [hM] at he ha hd
    have hdet := ent_det h
    rw [hM, hM, hM, hM] at hdet
    have hdetZ : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by exact_mod_cast hdet
    have hM10 : M 1 0 = c := by exact_mod_cast he
    have hA0 : 0 ≤ M 0 0 := by exact_mod_cast ha ▸ hx0
    have hD0 : 0 ≤ M 1 1 := by exact_mod_cast hd ▸ hy0
    have hAc : M 0 0 < c := by exact_mod_cast ha ▸ hxc
    have hDc : M 1 1 < c := by exact_mod_cast hd ▸ hyc
    refine ⟨((M 0 0).toNat, (M 1 1).toNat), ⟨⟨by omega, by omega⟩, ?_⟩, ?_, ?_⟩
    · have hmod : ((M 0 0).toNat * (M 1 1).toNat : ℤ) % c = 1 % c := by
        rw [Int.toNat_of_nonneg hA0, Int.toNat_of_nonneg hD0]
        have : M 0 0 * M 1 1 = 1 + M 0 1 * c := by rw [← hM10]; linarith
        rw [this, Int.add_mul_emod_self_right]
      exact_mod_cast hmod
    · rw [← ha]; exact_mod_cast Int.toNat_of_nonneg hA0
    · rw [← hd]; exact_mod_cast Int.toNat_of_nonneg hD0
  · rintro ⟨⟨a, d⟩, ⟨⟨ha, hd⟩, hmod⟩, rfl, rfl⟩
    have hmodZ : ((a * d : ℕ) : ℤ) % c = 1 % c := by exact_mod_cast hmod
    obtain ⟨k, hk⟩ := (show Int.ModEq c ((a * d : ℕ) : ℤ) 1 from hmodZ).symm.dvd
    refine ⟨by positivity, by exact_mod_cast ha, by positivity, by exact_mod_cast hd,
      intSL a k c d (by push_cast at hk; linarith),
      inGamma0_intSL q _ _ _ _ _ (Int.natCast_dvd_natCast.mpr hq), ?_, ?_, ?_⟩
    · exact (ent_intSL _ _ _ _ _).2.2.1
    · exact (ent_intSL _ _ _ _ _).1
    · exact (ent_intSL _ _ _ _ _).2.2.2

/-- `S_{∞∞}(m,n;c)` is the classical Kloosterman sum `∑_{ad ≡ 1 (c)} e((ma + nd)/c)`. -/
lemma kloostermanSum_one {q c : ℕ} (hq : q ∣ c) (m n : ℤ) :
    kloostermanSum q 1 1 m n c =
      ∑ p ∈ infReps c, eAdd (((m : ℝ) * p.1 + (n : ℝ) * p.2) / c) := by
  unfold kloostermanSum
  rw [doubleCosetReps_one hq, finsum_mem_coe_finset, Finset.sum_image]
  rintro ⟨a, d⟩ - ⟨a', d'⟩ - h
  simp only [Prod.mk.injEq, Nat.cast_inj] at h
  rw [h.1, h.2]

lemma infReps_eq_image {c : ℕ} (hc : 0 < c) :
    infReps c = (Kl.U c).image (fun x => (x, invMod x c)) := by
  have : NeZero c := ⟨hc.ne'⟩
  ext ⟨a, d⟩
  simp only [infReps, Kl.U, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hd⟩, hmod⟩
    have hZ : (a : ZMod c) * (d : ZMod c) = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' (a * d) 1 c).mpr hmod
      push_cast at this; exact this
    have hcop : Nat.Coprime a c := by
      rw [← ZMod.isUnit_iff_coprime]; exact IsUnit.of_mul_eq_one _ hZ
    refine ⟨a, ⟨ha, hcop⟩, rfl, ?_⟩
    unfold invMod
    rw [show ((a : ZMod c))⁻¹ = (d : ZMod c) from by
      rw [ZMod.inv_eq_of_mul_eq_one c _ _ hZ], ZMod.val_natCast, Nat.mod_eq_of_lt hd]
  · rintro ⟨x, ⟨hx, hcop⟩, rfl, rfl⟩
    refine ⟨⟨hx, Kl.invMod_lt c x hc⟩, ?_⟩
    have := Kl.inv_mul c x hc hcop
    rw [← ZMod.natCast_eq_natCast_iff']
    push_cast; exact this

/-- `S_{∞∞}(m,n;c)` equals yuju's classical `kloosterman m n c`. -/
lemma kloostermanSum_one_eq {q c : ℕ} (hc : 0 < c) (hq : q ∣ c) (m n : ℤ) :
    kloostermanSum q 1 1 m n c = kloosterman m n c := by
  rw [kloostermanSum_one hq, infReps_eq_image hc, Finset.sum_image]
  · rfl
  · intro x _ y _ h; exact (Prod.mk.injEq _ _ _ _ ▸ h).1

end Goldbach1745928.V7.Spectral
