import Goldbach1745928.V7.Transfer.UpperGoodBox

/-!
# Upper certificate (A): parameter helpers

* `exists_q`: arbitrarily large `q` with `q² e^{-aq} ≤ C`.
* `bdBudget_le`: `bdBudget (q m₀) m₀ η₂ ≤ 6q³ (q^q/m₀ + (q m₀)^q η₂)`.
* `vF_le_one`, `vF_nonneg'`: `0 ≤ vF s ≤ 1` for `s ≥ 1`.
-/

open Filter Finset
open scoped Topology

namespace Goldbach1745928.V7.Transfer

theorem exists_q {a C : ℝ} (ha : 0 < a) (hC : 0 < C) (Q₀ : ℕ) :
    ∃ q : ℕ, Q₀ ≤ q ∧ 1 ≤ q ∧ (q : ℝ) ^ 2 * Real.exp (-(a * q)) ≤ C := by
  have h1 : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(a * x))) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop ha)
    have h3 := this.div_const (a ^ 2)
    simp only [zero_div] at h3
    refine h3.congr fun x => ?_
    simp only [Function.comp, id]
    field_simp
  have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds hC)
  obtain ⟨q, hq⟩ := (h2.and (eventually_ge_atTop (max Q₀ 1))).exists
  exact ⟨q, (le_max_left _ _).trans hq.2, (le_max_right _ _).trans hq.2, hq.1⟩

theorem bdBudget_le {q m₀ : ℕ} (hq : 1 ≤ q) (hm₀ : 1 ≤ m₀) {η₂ : ℝ} (hη₂ : 0 ≤ η₂) :
    bdBudget (q * m₀) m₀ η₂ ≤
      6 * (q : ℝ) ^ 3 * ((q : ℝ) ^ q / m₀ + ((q * m₀ : ℕ) : ℝ) ^ q * η₂) := by
  unfold bdBudget
  set n := q * m₀
  have hm : (0 : ℝ) < m₀ := by exact_mod_cast hm₀
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hnr : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    exact_mod_cast this
  have hsub : (range (n + 1)).filter (fun j => (j + 1) * m₀ < n) ⊆ range q := by
    intro j hj
    have := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_range]
    by_contra h
    push Not at h
    have : n ≤ (j + 1) * m₀ := by
      calc n = q * m₀ := rfl
        _ ≤ (j + 1) * m₀ := Nat.mul_le_mul_right _ (by omega)
    omega
  set B := (q : ℝ) ^ q / m₀ + (n : ℝ) ^ q * η₂
  have hterm : ∀ j ∈ range q, (((2 * j ^ 2 + 4 * j) * n ^ (j - 1) : ℕ) : ℝ) *
      ((1 / (m₀ : ℝ)) ^ j + η₂) ≤ 6 * (q : ℝ) ^ 2 * B := by
    intro j hj
    have hjq : j < q := Finset.mem_range.mp hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have hB : (0 : ℝ) ≤ B := by positivity
      have : (0 : ℝ) ≤ 6 * (q : ℝ) ^ 2 * B := by positivity
      simpa using this
    have hc : (((2 * j ^ 2 + 4 * j : ℕ)) : ℝ) ≤ 6 * (q : ℝ) ^ 2 := by
      have : (j : ℝ) ≤ q := by exact_mod_cast hjq.le
      have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj0
      push_cast; nlinarith
    have e1 : (n : ℝ) ^ (j - 1) * (1 / (m₀ : ℝ)) ^ j = (q : ℝ) ^ (j - 1) / m₀ := by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel, n, Nat.cast_mul, mul_pow, pow_succ, one_div, inv_pow]
      field_simp
    have h2 : (q : ℝ) ^ (j - 1) ≤ (q : ℝ) ^ q := pow_le_pow_right₀ hqr (by omega)
    have h3 : (n : ℝ) ^ (j - 1) ≤ (n : ℝ) ^ q := pow_le_pow_right₀ hnr (by omega)
    have hinner : (n : ℝ) ^ (j - 1) * ((1 / (m₀ : ℝ)) ^ j + η₂) ≤ B := by
      rw [mul_add, e1]
      exact add_le_add (div_le_div_of_nonneg_right h2 hm.le)
        (mul_le_mul_of_nonneg_right h3 hη₂)
    push_cast
    calc ((2 * (j : ℝ) ^ 2 + 4 * j) * (n : ℝ) ^ (j - 1)) * ((1 / (m₀ : ℝ)) ^ j + η₂)
        = (2 * (j : ℝ) ^ 2 + 4 * j) * ((n : ℝ) ^ (j - 1) * ((1 / (m₀ : ℝ)) ^ j + η₂)) := by ring
      _ ≤ 6 * (q : ℝ) ^ 2 * B := by
        have : (0 : ℝ) ≤ (n : ℝ) ^ (j - 1) * ((1 / (m₀ : ℝ)) ^ j + η₂) := by positivity
        push_cast at hc
        exact mul_le_mul hc hinner this (by positivity)
  calc _ ≤ ∑ j ∈ range q, (((2 * j ^ 2 + 4 * j) * n ^ (j - 1) : ℕ) : ℝ) *
        ((1 / (m₀ : ℝ)) ^ j + η₂) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => by positivity
    _ ≤ ∑ _j ∈ range q, 6 * (q : ℝ) ^ 2 * B := Finset.sum_le_sum hterm
    _ = 6 * (q : ℝ) ^ 3 * B := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem vF_le_one {s : ℝ} (hs : 1 ≤ s) : Sieve.vF s ≤ 1 := by
  have h1 : Sieve.vF s ≤ Sieve.vF 1 :=
    Sieve.antitoneOn_vF (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr (by linarith)) hs
  have h2 : Sieve.vF 1 = 1 / 1 := Sieve.vF_eq_inv (by norm_num)
  rw [h2] at h1
  linarith

end Goldbach1745928.V7.Transfer
