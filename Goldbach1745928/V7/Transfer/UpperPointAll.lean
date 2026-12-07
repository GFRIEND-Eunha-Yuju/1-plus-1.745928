import Goldbach1745928.V7.Transfer.UpperGrid

/-!
# Upper certificate (A): pointwise inequality over a family of mark boxes

`upper_pointwise_all`: if disjoint mark boxes `Bm b` (`b ∈ s`) cover `D`, with residual
tops `Z b ≤ z` on `D ∩ Bm b`, then
`markCount N D z k ≤ ∑_b divSum (markBoxRho … (Bm b) …) k`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem lt_rpow_of_ex_lt {N p : ℕ} (hN : 1 < N) (hp : 1 ≤ p) {z : ℝ} (h : ex N p < z) :
    (p : ℝ) < (N : ℝ) ^ z := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  unfold ex at h
  rw [div_lt_iff₀ hl] at h
  rw [← Real.exp_log hp0, Real.rpow_def_of_pos (by positivity), mul_comm]
  exact Real.exp_lt_exp.mpr h

theorem coprime_flP_of_survives {N : ℕ} (hN : 1 < N) (hEven : Even N) {ξ z : ℝ} (hξ1 : ξ ≤ 1)
    (hξz : ξ ≤ z) {k : ℕ} (hs : Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ z) k) :
    k.Coprime (flP N ξ) := by
  refine Nat.coprime_of_dvd fun p hp hpk hpP => ?_
  obtain ⟨hlt, hpN⟩ := (prime_dvd_flP hp).mp hpP
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hle : (p : ℝ) ≤ N := by
    have := Real.rpow_le_rpow_of_exponent_le hN1 hξ1
    rw [Real.rpow_one] at this; linarith
  have h2 : 2 < p := by
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd (h ▸ even_iff_two_dvd.mp hEven) hpN
    · have := hp.two_le
      rcases Nat.lt_or_ge 2 p with h' | h'
      · exact h'
      · have : p = 2 := by omega
        subst this; exact absurd (even_iff_two_dvd.mp hEven) hpN
  have hmem : p ∈ allowedPrimes N := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by exact_mod_cast (show (p : ℝ) < N + 1 by linarith)), hp, h2, hpN⟩
  exact hs p hmem (lt_of_lt_of_le hlt (Real.rpow_le_rpow_of_exponent_le hN1 hξz)) hpk

theorem not_resL_dvd_of_survives {N : ℕ} (hN : 1 < N) {ξ Z z : ℝ} (hZz : Z ≤ z) {k : ℕ}
    (hs : Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ z) k) :
    ¬ ∃ p ∈ resL N ξ Z, p ∣ k := by
  rintro ⟨p, hp, hpk⟩
  obtain ⟨hpa, -, hpZ⟩ := mem_resL.mp hp
  have hp1 : 1 ≤ p := (prime_of_allowed hpa).one_lt.le
  exact hs p hpa (lt_rpow_of_ex_lt hN hp1 (lt_of_lt_of_le hpZ hZz)) hpk

/-- **Pointwise upper inequality over a family of mark boxes.** -/
theorem upper_pointwise_all {r N n m₀ : ℕ} (hN : 1 < N) (hEven : Even N) (hn : 0 < n)
    (hm₀ : 1 ≤ m₀) (hξ1 : (m₀ : ℝ) / n ≤ 1) {Dfl : ℕ} (hD1 : 1 < Dfl)
    (hD : ∀ p ∈ (flP N ((m₀ : ℝ) / n)).primeFactors, p < Dfl) (eps : ℝ)
    {D : Set (Fin r → ℝ)} {z : (Fin r → ℝ) → ℝ} {ι : Type*} (s : Finset ι) (Bm : ι → EBox r)
    (Z cap : ι → ℝ) (hcap : ∀ b ∈ s, cap b ≤ 1) (hZ : ∀ b ∈ s, ∀ i, Z b + 1 / n ≤ (Bm b).a i)
    (hξa : ∀ b ∈ s, ∀ i, (m₀ : ℝ) / n ≤ (Bm b).a i)
    (hcover : ∀ t ∈ D, ∃ b ∈ s, t ∈ (Bm b).set)
    (hzZ : ∀ b ∈ s, ∀ t ∈ D, t ∈ (Bm b).set → Z b ≤ z t)
    (hξz : ∀ t ∈ D, (m₀ : ℝ) / n ≤ z t) {k : ℕ} (hk : k ≠ 0) :
    markCount N D z k ≤ ∑ b ∈ s, divSum (markBoxRho N ((m₀ : ℝ) / n) Dfl eps (Bm b) n
      (SpG n m₀ (Z b) (cap b)) (SmG n m₀ (Z b) (cap b))) k := by
  set ξ : ℝ := (m₀ : ℝ) / n
  set A := (markTuples N D).filter fun ℓ => (∏ i, ℓ i) ∣ k ∧
    Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ z (expVec N ℓ)) k
  set Ab : ι → Finset (Fin r → ℕ) := fun b => A.filter fun ℓ => expVec N ℓ ∈ (Bm b).set
  have hmc : markCount N D z k = (A.card : ℝ) := by
    unfold markCount; rw [Finset.sum_boole]
  have hcov : A ⊆ s.biUnion Ab := by
    intro ℓ hℓ
    have hD' := ((Finset.mem_filter.mp (Finset.mem_filter.mp hℓ).1).2).2
    obtain ⟨b, hb, hmem⟩ := hcover _ hD'
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finset.mem_filter.mpr ⟨hℓ, hmem⟩⟩
  have hcard : (A.card : ℝ) ≤ ∑ b ∈ s, ((Ab b).card : ℝ) := by
    have := (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    exact_mod_cast this
  rw [hmc]
  refine hcard.trans (Finset.sum_le_sum fun b hb => ?_)
  refine le_trans ?_ (markBox_pointwise_grid hN hn hm₀ hD1 hD eps (Bm b) (hcap b hb)
    (hZ b hb) (hξa b hb) hk)
  rcases (Ab b).eq_empty_or_nonempty with he | ⟨ℓ₀, hℓ₀⟩
  · rw [he, Finset.card_empty, Nat.cast_zero]
    positivity
  · obtain ⟨hA0, hB0⟩ := Finset.mem_filter.mp hℓ₀
    obtain ⟨hm0, -, hs0⟩ := Finset.mem_filter.mp hA0
    have hD0 := (Finset.mem_filter.mp hm0).2.2
    have hz0 := hzZ b hb _ hD0 hB0
    rw [if_pos (coprime_flP_of_survives hN hEven hξ1 (hξz _ hD0) hs0),
      if_neg (not_resL_dvd_of_survives hN hz0 hs0), one_mul, one_mul]
    norm_cast
    refine Finset.card_le_card fun ℓ hℓ => ?_
    obtain ⟨hA, hB⟩ := Finset.mem_filter.mp hℓ
    obtain ⟨hm, hdv, -⟩ := Finset.mem_filter.mp hA
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).1, hB⟩, hdv⟩

end Goldbach1745928.V7.Transfer
