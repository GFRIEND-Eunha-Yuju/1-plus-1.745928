import Mathlib

/-!
# Partial summation with the twist `n^{iτ}` (Lichtman (9.23)) (owner: spec2)
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

lemma twist_diff_le (τ : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    ‖((i + 1 : ℕ) : ℂ) ^ ((τ : ℂ) * I) - ((i : ℕ) : ℂ) ^ ((τ : ℂ) * I)‖ ≤ |τ| / i := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
  have e : ∀ n : ℕ, 0 < n → ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) =
      Complex.exp (I * ((τ * Real.log n : ℝ) : ℂ)) := by
    intro n hn
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg n)]
    congr 1; push_cast; ring
  rw [e (i + 1) (by omega), e i hi]
  have h1 : Complex.exp (I * ((τ * Real.log (i + 1 : ℕ) : ℝ) : ℂ)) -
      Complex.exp (I * ((τ * Real.log i : ℝ) : ℂ)) =
      Complex.exp (I * ((τ * Real.log i : ℝ) : ℂ)) *
        (Complex.exp (I * ((τ * (Real.log (i + 1 : ℕ) - Real.log i) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
  rw [Real.norm_eq_abs, abs_mul, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg τ)
  have hlog : Real.log ((i + 1 : ℕ) : ℝ) - Real.log i = Real.log (1 + 1 / i) := by
    rw [← Real.log_div (by positivity) hi0.ne']; congr 1; push_cast; field_simp
  have hpos : (0 : ℝ) ≤ 1 / i := by positivity
  rw [hlog, abs_of_nonneg (Real.log_nonneg (by linarith))]
  have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / i)
  rw [one_div] at this ⊢
  linarith

lemma range_succ_ind (v : ℕ → ℂ) (a n : ℕ) :
    ∑ k ∈ range (n + 1), (if a < k then v k else 0) = ∑ k ∈ Ioc a n, v k := by
  rw [← Finset.sum_filter]
  congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]; omega

/-- Abel summation with the twist `n^{iτ}` and Cauchy–Schwarz. -/
theorem abel_twist (v : ℕ → ℂ) {a N1 : ℕ} (h : a < N1) (τ : ℝ) :
    ‖∑ n ∈ Ioc a N1, ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * v n‖ ^ 2 ≤
      2 * ‖∑ k ∈ Ioc a N1, v k‖ ^ 2 +
        2 * (τ ^ 2 * ∑ i ∈ Ioc a (N1 - 1), (1 / (i : ℝ))) *
          ∑ i ∈ Ioc a (N1 - 1), ‖∑ k ∈ Ioc a i, v k‖ ^ 2 / i := by
  set f : ℕ → ℂ := fun n => ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I)
  set g : ℕ → ℂ := fun k => if a < k then v k else 0
  have hab := Finset.sum_Ioc_by_parts f g h
  simp only [smul_eq_mul] at hab
  have hl : ∑ n ∈ Ioc a N1, f n * g n = ∑ n ∈ Ioc a N1, ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * v n :=
    Finset.sum_congr rfl fun n hn => by
      simp only [g, f, if_pos (Finset.mem_Ioc.mp hn).1]
  simp only [g, range_succ_ind, Finset.Ioc_self, Finset.sum_empty, mul_zero, sub_zero] at hab
  rw [← hl, hab]
  set Z := ∑ i ∈ Ioc a (N1 - 1), (f (i + 1) - f i) * ∑ k ∈ Ioc a i, v k
  have hf : ‖f N1‖ = 1 := by
    simp only [f]
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]; simp
  have hZ : ‖Z‖ ≤ ∑ i ∈ Ioc a (N1 - 1), (|τ| / Real.sqrt i) * (‖∑ k ∈ Ioc a i, v k‖ / Real.sqrt i) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hi1 : 1 ≤ i := by have := (Finset.mem_Ioc.mp hi).1; omega
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi1
    rw [norm_mul]
    have hs : |τ| / Real.sqrt i * (‖∑ k ∈ Ioc a i, v k‖ / Real.sqrt i) =
        |τ| / i * ‖∑ k ∈ Ioc a i, v k‖ := by
      rw [div_mul_div_comm, Real.mul_self_sqrt hi0.le]; ring
    rw [hs]
    exact mul_le_mul_of_nonneg_right (twist_diff_le τ hi1) (norm_nonneg _)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Ioc a (N1 - 1)) (fun i => |τ| / Real.sqrt i)
    (fun i => ‖∑ k ∈ Ioc a i, v k‖ / Real.sqrt i)
  have hsq1 : ∑ i ∈ Ioc a (N1 - 1), (|τ| / Real.sqrt i) ^ 2 =
      τ ^ 2 * ∑ i ∈ Ioc a (N1 - 1), (1 / (i : ℝ)) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg i)]; ring
  have hsq2 : ∑ i ∈ Ioc a (N1 - 1), (‖∑ k ∈ Ioc a i, v k‖ / Real.sqrt i) ^ 2 =
      ∑ i ∈ Ioc a (N1 - 1), ‖∑ k ∈ Ioc a i, v k‖ ^ 2 / i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg i)]
  rw [hsq1, hsq2] at hCS
  have hZ2 : ‖Z‖ ^ 2 ≤ (τ ^ 2 * ∑ i ∈ Ioc a (N1 - 1), (1 / (i : ℝ))) *
      ∑ i ∈ Ioc a (N1 - 1), ‖∑ k ∈ Ioc a i, v k‖ ^ 2 / i := by
    have h0 : 0 ≤ ‖Z‖ := norm_nonneg _
    calc ‖Z‖ ^ 2 ≤ (∑ i ∈ Ioc a (N1 - 1), (|τ| / Real.sqrt i) *
          (‖∑ k ∈ Ioc a i, v k‖ / Real.sqrt i)) ^ 2 := pow_le_pow_left₀ h0 hZ 2
      _ ≤ _ := hCS
  have hX : ‖f N1 * ∑ k ∈ Ioc a N1, v k‖ = ‖∑ k ∈ Ioc a N1, v k‖ := by rw [norm_mul, hf, one_mul]
  have htri := norm_sub_le (f N1 * ∑ k ∈ Ioc a N1, v k) Z
  rw [hX] at htri
  have h0 : 0 ≤ ‖f N1 * ∑ k ∈ Ioc a N1, v k - Z‖ := norm_nonneg _
  calc ‖f N1 * ∑ k ∈ Ioc a N1, v k - Z‖ ^ 2 ≤ (‖∑ k ∈ Ioc a N1, v k‖ + ‖Z‖) ^ 2 :=
        pow_le_pow_left₀ h0 htri 2
    _ ≤ 2 * ‖∑ k ∈ Ioc a N1, v k‖ ^ 2 + 2 * ‖Z‖ ^ 2 := by
        nlinarith [sq_nonneg (‖∑ k ∈ Ioc a N1, v k‖ - ‖Z‖)]
    _ ≤ 2 * ‖∑ k ∈ Ioc a N1, v k‖ ^ 2 + 2 * ((τ ^ 2 * ∑ i ∈ Ioc a (N1 - 1), (1 / (i : ℝ))) *
          ∑ i ∈ Ioc a (N1 - 1), ‖∑ k ∈ Ioc a i, v k‖ ^ 2 / i) := by linarith [hZ2]
    _ = _ := by ring

end Goldbach1745928.V7.Spectral
