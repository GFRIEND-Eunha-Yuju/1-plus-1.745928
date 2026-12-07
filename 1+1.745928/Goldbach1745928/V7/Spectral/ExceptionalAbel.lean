import Goldbach1745928.V7.Spectral.ExceptionalAvg

/-!
# Linear twisted Abel summation in one and two variables (owner: spec2)

`‖∑_{a<n≤N₁} n^{iτ} v_n‖ ≤ ‖V(N₁)‖ + ∑_{a<i<N₁} (|τ|/i) ‖V(i)‖`, `V(i) = ∑_{a<k≤i} v_k`,
and the version for families summed over a finite index set (`abel2_family`), used for
Lichtman's bound of `T` in the proof of (9.19).
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

/-- One-variable linear Abel bound with the twist `n^{iτ}`. -/
theorem abel_lin (v : ℕ → ℂ) {a N1 : ℕ} (ha : 1 ≤ a) (h : a < N1) (τ : ℝ) :
    ‖∑ n ∈ Ioc a N1, ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * v n‖ ≤
      ‖∑ k ∈ Ioc a N1, v k‖ + ∑ i ∈ Ioc a (N1 - 1), |τ| / i * ‖∑ k ∈ Ioc a i, v k‖ := by
  set f : ℕ → ℂ := fun n => ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I)
  set g : ℕ → ℂ := fun k => if a < k then v k else 0
  have hab := Finset.sum_Ioc_by_parts f g h
  simp only [smul_eq_mul] at hab
  have hl : ∑ n ∈ Ioc a N1, f n * g n = ∑ n ∈ Ioc a N1, ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * v n :=
    Finset.sum_congr rfl fun n hn => by
      simp only [g, f, if_pos (Finset.mem_Ioc.mp hn).1]
  simp only [g, range_succ_ind, Finset.Ioc_self, Finset.sum_empty, mul_zero, sub_zero] at hab
  rw [← hl, hab]
  have hf : ‖f N1‖ = 1 := by
    simp only [f]
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    simp
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, hf, one_mul]
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [norm_mul]
    have hi1 : 1 ≤ i := le_trans ha (Finset.mem_Ioc.mp hi).1.le
    exact mul_le_mul_of_nonneg_right (twist_diff_le τ hi1) (norm_nonneg _)

/-- Family version: if `∑_k ‖V_k(i)‖ ≤ B` for every `a < i ≤ N₁` then
`∑_k ‖∑_n n^{iτ} v_k(n)‖ ≤ (1 + |τ| S₁) B`, `S₁ = ∑_{a<i<N₁} 1/i`. -/
theorem abel_family {ι : Type*} (K : Finset ι) (v : ι → ℕ → ℂ) {a N1 : ℕ} (ha : 1 ≤ a)
    (h : a < N1) (τ : ℝ) {B : ℝ}
    (hB : ∀ i, a < i → i ≤ N1 → ∑ k ∈ K, ‖∑ n ∈ Ioc a i, v k n‖ ≤ B) :
    ∑ k ∈ K, ‖∑ n ∈ Ioc a N1, ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * v k n‖ ≤
      (1 + |τ| * ∑ i ∈ Ioc a (N1 - 1), (1 / (i : ℝ))) * B := by
  refine (Finset.sum_le_sum fun k _ => abel_lin (v k) ha h τ).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have h2 : ∀ i ∈ Ioc a (N1 - 1), ∑ k ∈ K, |τ| / i * ‖∑ n ∈ Ioc a i, v k n‖ ≤
      |τ| * (1 / (i : ℝ)) * B := by
    intro i hi
    rw [← Finset.mul_sum, div_eq_mul_one_div]
    have hi' := Finset.mem_Ioc.mp hi
    exact mul_le_mul_of_nonneg_left (hB i hi'.1 (by omega)) (by positivity)
  refine (add_le_add (hB N1 h le_rfl) (Finset.sum_le_sum h2)).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum]; ring

/-- Two-variable family version: if `∑_k ‖∑_{a<m≤M'} ∑_{a<n≤N'} S_k(m,n)‖ ≤ B` for all
`a < M', N' ≤ N₁`, then the doubly twisted sums satisfy the bound with `(1 + |τ| S₁)²`. -/
theorem abel2_family {ι : Type*} (K : Finset ι) (S : ι → ℕ → ℕ → ℂ) {a N1 : ℕ} (ha : 1 ≤ a)
    (h : a < N1) (τ : ℝ) {B : ℝ}
    (hB : ∀ M', a < M' → M' ≤ N1 → ∀ N', a < N' → N' ≤ N1 →
      ∑ k ∈ K, ‖∑ m ∈ Ioc a M', ∑ n ∈ Ioc a N', S k m n‖ ≤ B) :
    ∑ k ∈ K, ‖∑ m ∈ Ioc a N1, ∑ n ∈ Ioc a N1,
        ((m : ℕ) : ℂ) ^ ((τ : ℂ) * I) * ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * S k m n‖ ≤
      (1 + |τ| * ∑ i ∈ Ioc a (N1 - 1), (1 / (i : ℝ))) ^ 2 * B := by
  set c := 1 + |τ| * ∑ i ∈ Ioc a (N1 - 1), (1 / (i : ℝ))
  have hc : 0 ≤ c := by positivity
  have e : ∀ k, ∑ m ∈ Ioc a N1, ∑ n ∈ Ioc a N1,
      ((m : ℕ) : ℂ) ^ ((τ : ℂ) * I) * ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * S k m n =
      ∑ m ∈ Ioc a N1, ((m : ℕ) : ℂ) ^ ((τ : ℂ) * I) *
        ∑ n ∈ Ioc a N1, ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * S k m n := by
    intro k
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  simp_rw [e]
  rw [sq, mul_assoc]
  refine abel_family K (fun k m => ∑ n ∈ Ioc a N1, ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * S k m n)
    ha h τ (fun M' h1 h2 => ?_)
  have e2 : ∀ k, ∑ m ∈ Ioc a M', ∑ n ∈ Ioc a N1, ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * S k m n =
      ∑ n ∈ Ioc a N1, ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * ∑ m ∈ Ioc a M', S k m n := by
    intro k
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => by rw [Finset.mul_sum]
  simp_rw [e2]
  refine abel_family K (fun k n => ∑ m ∈ Ioc a M', S k m n) ha h τ (fun N' h3 h4 => ?_)
  have := hB M' h1 h2 N' h3 h4
  calc ∑ k ∈ K, ‖∑ n ∈ Ioc a N', ∑ m ∈ Ioc a M', S k m n‖
      = ∑ k ∈ K, ‖∑ m ∈ Ioc a M', ∑ n ∈ Ioc a N', S k m n‖ := by
        refine Finset.sum_congr rfl fun k _ => ?_; rw [Finset.sum_comm]
    _ ≤ B := this

end Goldbach1745928.V7.Spectral
