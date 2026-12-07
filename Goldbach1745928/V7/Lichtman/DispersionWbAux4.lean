import Goldbach1745928.V7.Lichtman.DispersionWbAux2
import Goldbach1745928.V7.Lichtman.DispersionWmAux1

/-! # Aux for `LeafWbad`: counting `n₂` for fixed `(ℓ, m, n₁)` -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- A pairwise congruent subset of a dyadic block. -/
theorem wb_card_class {N : ℝ} (hN : 0 ≤ N) (P : ℕ → Prop) {d : ℕ} (hd : 1 ≤ d)
    (hP : ∀ n ∈ dyadic N, ∀ n' ∈ dyadic N, P n → P n' → (d : ℤ) ∣ (n : ℤ) - n') :
    ∑ n ∈ dyadic N, (if P n then (1 : ℝ) else 0) ≤ N / d + 1 := by
  rw [Finset.sum_boole]
  apply wb_card_le_of_pairwise _ hd N N hN
  · intro n hn
    have := ((mem_dyadic hN).mp (mem_filter.mp hn).1)
    constructor <;> linarith
  · intro n hn n' hn'
    exact hP n (mem_filter.mp hn).1 n' (mem_filter.mp hn').1 (mem_filter.mp hn).2
      (mem_filter.mp hn').2

theorem wbA_dvd {a : ℤ} {ℓ m n n' : ℕ} (h : wbA a ℓ m n) (h' : wbA a ℓ m n') :
    (ℓ : ℤ) ∣ (n : ℤ) - n' :=
  wb_dvd_sub_of_dvd h.2.2 h.1 h'.1

/-- `#{n : wbA ℓ m n} ≤ N/ℓ + 1`. -/
theorem wb_A_le {N : ℝ} (hN : 0 ≤ N) (a : ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : ℕ) :
    ∑ n ∈ dyadic N, (if wbA a ℓ m n then (1 : ℝ) else 0) ≤ N / ℓ + 1 :=
  wb_card_class hN _ hℓ fun _ _ _ _ h h' => wbA_dvd h h'

/-- Close pairs. -/
theorem wb_close_le {N : ℝ} (_hN : 0 ≤ N) (a : ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m n₁ : ℕ)
    (h₁ : wbA a ℓ m n₁) {h : ℝ} (hh : 0 ≤ h) :
    ∑ n₂ ∈ dyadic N, (if wbA a ℓ m n₂ ∧ |(n₁ : ℝ) - n₂| < h then (1 : ℝ) else 0) ≤
      1 + 2 * h / ℓ := by
  have hpt : ∀ n₂, (if wbA a ℓ m n₂ ∧ |(n₁ : ℝ) - n₂| < h then (1 : ℝ) else 0) ≤
      (if n₂ = n₁ then (1 : ℝ) else 0) +
        (if n₂ ≡ n₁ [MOD ℓ] ∧ n₂ ≠ n₁ ∧ |(n₂ : ℝ) - n₁| < h then 1 else 0) := by
    intro n₂
    by_cases hc : wbA a ℓ m n₂ ∧ |(n₁ : ℝ) - n₂| < h
    · rw [if_pos hc]
      by_cases he : n₂ = n₁
      · rw [if_pos he]; split_ifs <;> norm_num
      · rw [if_neg he, if_pos]
        · norm_num
        refine ⟨(Nat.modEq_iff_dvd.mpr (wbA_dvd h₁ hc.1)), he, ?_⟩
        rw [abs_sub_comm]; exact hc.2
    · rw [if_neg hc]; split_ifs <;> norm_num
  refine (sum_le_sum fun n₂ _ => hpt n₂).trans ?_
  rw [sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have h1 : (((dyadic N).filter (fun n₂ => n₂ = n₁)).card : ℝ) ≤ 1 := by
    have : ((dyadic N).filter (fun n₂ => n₂ = n₁)).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy => by
        have e1 : x = n₁ := (mem_filter.mp hx).2
        have e2 : y = n₁ := (mem_filter.mp hy).2
        rw [e1, e2]
    exact_mod_cast this
  have h2 := wm_card_close_offdiag_le (dyadic N) hh (n₀ := n₁) (m := ℓ) (by omega)
  linarith

/-- `#{n : wbA ℓ m n, ℓp ∣ ...}`: a class mod `ℓp`. -/
theorem wb_class_lp_le {N : ℝ} (hN : 0 ≤ N) {ℓ p : ℕ} (hℓ : 1 ≤ ℓ) (hp : p.Prime)
    (Pn : ℕ → Prop)
    (hP : ∀ n ∈ dyadic N, ∀ n' ∈ dyadic N, Pn n → Pn n' →
      (ℓ : ℤ) ∣ (n : ℤ) - n' ∧ (p : ℤ) ∣ (n : ℤ) - n') (hpl : ¬ p ∣ ℓ) :
    ∑ n ∈ dyadic N, (if Pn n then (1 : ℝ) else 0) ≤ N / (ℓ * p : ℕ) + 1 := by
  apply wb_card_class hN _ (Nat.one_le_iff_ne_zero.mpr (by
    have := hp.pos; positivity))
  intro n hn n' hn' h h'
  obtain ⟨d1, d2⟩ := hP n hn n' hn' h h'
  have hc : IsCoprime (ℓ : ℤ) (p : ℤ) := by
    rw [Nat.isCoprime_iff_coprime]
    exact (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpl))
  push_cast
  exact hc.mul_dvd d1 d2

/-- An existential indicator is at most the sum over a finset of witnesses. -/
theorem wb_ite_exists_le (T : Finset ℕ) (Pp : ℕ → Prop) (hT : ∀ p, Pp p → p ∈ T) :
    (if ∃ p, Pp p then (1 : ℝ) else 0) ≤ ∑ p ∈ T, (if Pp p then (1 : ℝ) else 0) := by
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    have := Finset.single_le_sum (f := fun p => if Pp p then (1 : ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) (hT p hp)
    simpa [hp] using this
  · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num

/-- Case (ii): a common prime `p > z` of `n₁, n₂` with `p ∤ ℓ`. -/
theorem wb_ii_le {N : ℝ} (hN : 0 ≤ N) (a : ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m n₁ : ℕ) (hn₁ : n₁ ≠ 0)
    {z : ℝ} (hz : 0 < z) :
    ∑ n₂ ∈ dyadic N, (if ∃ p : ℕ, wbA a ℓ m n₂ ∧ p.Prime ∧ z < p ∧ p ∣ n₁ ∧ p ∣ n₂ ∧ ¬ p ∣ ℓ
        then (1 : ℝ) else 0) ≤
      (n₁.primeFactors.card : ℝ) * (N / (ℓ * z) + 1) := by
  have hpt := fun n₂ => wb_ite_exists_le n₁.primeFactors
    (fun p => wbA a ℓ m n₂ ∧ p.Prime ∧ z < p ∧ p ∣ n₁ ∧ p ∣ n₂ ∧ ¬ p ∣ ℓ)
    (fun p hp => Nat.mem_primeFactors.mpr ⟨hp.2.1, hp.2.2.2.1, hn₁⟩)
  refine (sum_le_sum fun n₂ _ => hpt n₂).trans ?_
  rw [Finset.sum_comm]
  calc _ ≤ ∑ p ∈ n₁.primeFactors, (N / (ℓ * z) + 1) := sum_le_sum fun p _ => ?_
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  by_cases hc : p.Prime ∧ z < p ∧ p ∣ n₁ ∧ ¬ p ∣ ℓ
  · refine (wb_class_lp_le hN hℓ hc.1 _ ?_ hc.2.2.2).trans ?_
    · intro n hn n' hn' h h'
      exact ⟨wbA_dvd h.1 h'.1, dvd_sub (Int.natCast_dvd_natCast.mpr h.2.2.2.2.1)
        (Int.natCast_dvd_natCast.mpr h'.2.2.2.2.1)⟩
    · have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      have hzp : z ≤ (p : ℝ) := hc.2.1.le
      push_cast
      gcongr
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun n₂ _ => ?_)) (by positivity)
    split_ifs with h
    · exact absurd ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩ hc
    · rfl

/-- Case (i): a prime `p > z`, `p ∤ a`, `p ∣ X₁`, `ℓp ∣ X₂`. -/
theorem wb_i_le {N : ℝ} (hN : 0 ≤ N) (a : ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m n₁ : ℕ)
    (hX : wbX a m n₁ ≠ 0) {z : ℝ} (hz : 0 < z) :
    ∑ n₂ ∈ dyadic N, (if ∃ p : ℕ, wbA a ℓ m n₂ ∧ p.Prime ∧ z < p ∧ p.Coprime a.natAbs ∧
        (p : ℤ) ∣ wbX a m n₁ ∧ ((ℓ * p : ℕ) : ℤ) ∣ wbX a m n₂ then (1 : ℝ) else 0) ≤
      ((wbX a m n₁).natAbs.primeFactors.card : ℝ) * (N / (ℓ * z) + 1) := by
  have hpt := fun n₂ => wb_ite_exists_le (wbX a m n₁).natAbs.primeFactors
    (fun p => wbA a ℓ m n₂ ∧ p.Prime ∧ z < p ∧ p.Coprime a.natAbs ∧
        (p : ℤ) ∣ wbX a m n₁ ∧ ((ℓ * p : ℕ) : ℤ) ∣ wbX a m n₂)
    (fun p hp => Nat.mem_primeFactors.mpr ⟨hp.2.1, Int.natCast_dvd.mp hp.2.2.2.2.1,
      Int.natAbs_ne_zero.mpr hX⟩)
  refine (sum_le_sum fun n₂ _ => hpt n₂).trans ?_
  rw [Finset.sum_comm]
  calc _ ≤ ∑ p ∈ (wbX a m n₁).natAbs.primeFactors, (N / (ℓ * z) + 1) :=
        sum_le_sum fun p _ => ?_
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  by_cases hc : p.Prime ∧ z < p ∧ p.Coprime a.natAbs
  · have hd : 1 ≤ ℓ * p := Nat.one_le_iff_ne_zero.mpr (by have := hc.1.pos; positivity)
    refine (wb_card_class hN _ hd ?_).trans ?_
    · intro n hn n' hn' h h'
      have hco : (ℓ * p).Coprime a.natAbs := Nat.Coprime.mul_left h.1.2.2 hc.2.2
      exact wb_dvd_sub_of_dvd hco h.2.2.2.2.2 h'.2.2.2.2.2
    · have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
      have hzp : z ≤ (p : ℝ) := hc.2.1.le
      push_cast
      gcongr
  · refine le_trans (le_of_eq (Finset.sum_eq_zero fun n₂ _ => ?_)) (by positivity)
    split_ifs with h
    · exact absurd ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩ hc
    · rfl

theorem wb_pos_of_mem_dyadic {N : ℝ} {n : ℕ} (h : n ∈ dyadic N) : 0 < n := by
  unfold dyadic at h
  exact (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp h).1

/-- All three bad cases, `n₂`-sum. -/
theorem wb_bad_n2_le {N : ℝ} (hN : 0 ≤ N) (a : ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m n₁ : ℕ)
    (hA₁ : wbA a ℓ m n₁) (hn₁ : n₁ ≠ 0) {z : ℝ} (hz : 0 < z) (Cl x : ℝ)
    (hh : 0 ≤ N / Real.log x ^ Cl) :
    ∑ n₂ ∈ dyadic N, (if wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂ then (1 : ℝ) else 0) ≤
      (1 + 2 * (N / Real.log x ^ Cl) / ℓ) +
        (n₁.primeFactors.card : ℝ) * (N / (ℓ * z) + 1) +
        ((wbX a m n₁).natAbs.primeFactors.card : ℝ) * (N / (ℓ * z) + 1) := by
  have h3 := wb_close_le hN a hℓ m n₁ hA₁ hh
  have h2 := wb_ii_le hN a hℓ m n₁ hn₁ hz
  have h1 := wb_i_le hN a hℓ m n₁ hA₁.2.1 hz
  have hpt : ∀ n₂, (if wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂ then (1 : ℝ) else 0) ≤
      (if wbA a ℓ m n₂ ∧ |(n₁ : ℝ) - n₂| < N / Real.log x ^ Cl then (1 : ℝ) else 0) +
      (if ∃ p : ℕ, wbA a ℓ m n₂ ∧ p.Prime ∧ z < p ∧ p ∣ n₁ ∧ p ∣ n₂ ∧ ¬ p ∣ ℓ
        then (1 : ℝ) else 0) +
      (if ∃ p : ℕ, wbA a ℓ m n₂ ∧ p.Prime ∧ z < p ∧ p.Coprime a.natAbs ∧
        (p : ℤ) ∣ wbX a m n₁ ∧ ((ℓ * p : ℕ) : ℤ) ∣ wbX a m n₂ then (1 : ℝ) else 0) := by
    intro n₂
    have e1 : 0 ≤ (if wbA a ℓ m n₂ ∧ |(n₁ : ℝ) - n₂| < N / Real.log x ^ Cl then (1 : ℝ)
      else 0) := by split_ifs <;> norm_num
    have e2 : 0 ≤ (if ∃ p : ℕ, wbA a ℓ m n₂ ∧ p.Prime ∧ z < p ∧ p ∣ n₁ ∧ p ∣ n₂ ∧ ¬ p ∣ ℓ
        then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have e3 : 0 ≤ (if ∃ p : ℕ, wbA a ℓ m n₂ ∧ p.Prime ∧ z < p ∧ p.Coprime a.natAbs ∧
        (p : ℤ) ∣ wbX a m n₁ ∧ ((ℓ * p : ℕ) : ℤ) ∣ wbX a m n₂ then (1 : ℝ) else 0) := by
      split_ifs <;> norm_num
    by_cases hb : wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂
    · rw [if_pos hb]
      obtain ⟨hA, hbad⟩ := hb
      rcases hbad with ⟨p, hp, hzp, hpa, hd1, hd2⟩ | ⟨p, hp, hzp, h1p, h2p, hpl, _⟩ | ⟨hcl, _⟩
      · have hc : ∃ p : ℕ, wbA a ℓ m n₂ ∧ p.Prime ∧ z < p ∧ p.Coprime a.natAbs ∧
            (p : ℤ) ∣ wbX a m n₁ ∧ ((ℓ * p : ℕ) : ℤ) ∣ wbX a m n₂ :=
          ⟨p, hA, hp, hzp, hpa, hd1, hd2⟩
        rw [if_pos hc]; linarith
      · have hc : ∃ p : ℕ, wbA a ℓ m n₂ ∧ p.Prime ∧ z < p ∧ p ∣ n₁ ∧ p ∣ n₂ ∧ ¬ p ∣ ℓ :=
          ⟨p, hA, hp, hzp, h1p, h2p, hpl⟩
        rw [if_pos hc]; linarith
      · have hc : wbA a ℓ m n₂ ∧ |(n₁ : ℝ) - n₂| < N / Real.log x ^ Cl := ⟨hA, hcl⟩
        rw [if_pos hc]; linarith
    · rw [if_neg hb]; linarith
  refine (sum_le_sum fun n₂ _ => hpt n₂).trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  linarith

/-- The bad pairs for fixed `(ℓ, m)`. -/
theorem wb_bad_lm_le {N : ℝ} (hN : 0 ≤ N) (a : ℤ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (m : ℕ)
    {z : ℝ} (hz : 0 < z) (Cl x : ℝ) (hh : 0 ≤ N / Real.log x ^ Cl) {W : ℝ}
    (hW0 : 0 ≤ W) (hW : ∀ n₁ ∈ dyadic N, wbA a ℓ m n₁ →
      (n₁.primeFactors.card : ℝ) ≤ W ∧ ((wbX a m n₁).natAbs.primeFactors.card : ℝ) ≤ W) :
    ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
        (if wbA a ℓ m n₁ ∧ wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂ then (1 : ℝ) else 0) ≤
      (N / ℓ + 1) * ((1 + 2 * (N / Real.log x ^ Cl) / ℓ) + 2 * W * (N / (ℓ * z) + 1)) := by
  have hpt : ∀ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
      (if wbA a ℓ m n₁ ∧ wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂ then (1 : ℝ) else 0) ≤
      (if wbA a ℓ m n₁ then (1 : ℝ) else 0) *
        ((1 + 2 * (N / Real.log x ^ Cl) / ℓ) + 2 * W * (N / (ℓ * z) + 1)) := by
    intro n₁ hn₁
    by_cases hA : wbA a ℓ m n₁
    · rw [if_pos hA, one_mul]
      have hn0 : n₁ ≠ 0 := (wb_pos_of_mem_dyadic hn₁).ne'
      have := wb_bad_n2_le hN a hℓ m n₁ hA hn0 hz Cl x hh
      obtain ⟨w1, w2⟩ := hW n₁ hn₁ hA
      have hq : 0 ≤ N / (ℓ * z) + 1 := by positivity
      have : ∑ n₂ ∈ dyadic N, (if wbA a ℓ m n₁ ∧ wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂
          then (1 : ℝ) else 0) =
          ∑ n₂ ∈ dyadic N, (if wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂ then (1 : ℝ) else 0) :=
        sum_congr rfl fun n₂ _ => by simp only [hA, true_and]
      rw [this]
      nlinarith
    · rw [if_neg hA, zero_mul]
      exact le_of_eq (sum_eq_zero fun n₂ _ => if_neg fun h => hA h.1)
  have hB : 0 ≤ (1 + 2 * (N / Real.log x ^ Cl) / ℓ) + 2 * W * (N / (ℓ * z) + 1) := by
    positivity
  refine (sum_le_sum hpt).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (wb_A_le hN a hℓ m) hB

-- PLACEHOLDER_WB4

end

end Goldbach1745928.V7.Lichtman
