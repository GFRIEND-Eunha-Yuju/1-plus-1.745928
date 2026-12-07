import Goldbach1745928.V7.Spectral.ExceptionalAvg

/-!
# Polarization for the bilinear Kuznetsov forms (Lemma 9.2, owner: spec2)

`4 B(x,y) = B(x+y) - i B(x+iy) - B(x-y) + i B(x-iy)` with
`B(x,y) = ∑_{m,n} conj(x_m) y_n K_{mn}` and `B(u) = B(u,u)`; and the bounds
`excTerm(x + c y) ≤ 2 excTerm(x) + 2 excTerm(y)` for `|c| = 1`.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

/-- `B(x,y) = ∑_{m,n∈s} conj(x_m) y_n K_{mn}`. -/
def bil (s : Finset ℕ) (K : ℕ → ℕ → ℂ) (x y : ℕ → ℂ) : ℂ :=
  ∑ m ∈ s, ∑ n ∈ s, conj (x m) * y n * K m n

theorem polar (s : Finset ℕ) (K : ℕ → ℕ → ℂ) (x y : ℕ → ℂ) :
    4 * bil s K x y = bil s K (x + y) (x + y) - I * bil s K (x + I • y) (x + I • y)
      - bil s K (x - y) (x - y) + I * bil s K (x - I • y) (x - I • y) := by
  unfold bil
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_add, map_sub,
    map_mul, conj_I]
  ring_nf
  rw [I_sq]
  ring

lemma norm_bil_le (s : Finset ℕ) (K : ℕ → ℕ → ℂ) (x y : ℕ → ℂ) :
    ‖bil s K x y‖ ≤ (‖bil s K (x + y) (x + y)‖ + ‖bil s K (x + I • y) (x + I • y)‖
      + ‖bil s K (x - y) (x - y)‖ + ‖bil s K (x - I • y) (x - I • y)‖) / 4 := by
  have h := congrArg norm (polar s K x y)
  rw [norm_mul] at h
  simp only [show ‖(4 : ℂ)‖ = 4 by simp] at h
  rw [le_div_iff₀ (by norm_num), mul_comm, h]
  refine (norm_add_le _ _).trans ?_
  have h1 := norm_sub_le (bil s K (x + y) (x + y) - I * bil s K (x + I • y) (x + I • y))
    (bil s K (x - y) (x - y))
  have h2 := norm_sub_le (bil s K (x + y) (x + y)) (I * bil s K (x + I • y) (x + I • y))
  rw [norm_mul, norm_I, one_mul] at h2
  rw [norm_mul, norm_I, one_mul]
  linarith

lemma norm_sq_add_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have := norm_add_le a b
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a + b), norm_nonneg a, norm_nonneg b]

lemma lin_combo (s : Finset ℕ) (v x y : ℕ → ℂ) (c : ℂ) :
    ∑ n ∈ s, (x + c • y) n * v n = ∑ n ∈ s, x n * v n + c * ∑ n ∈ s, y n * v n := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

lemma excTerm_combo_le {q : ℕ} (D : SpectralData q) {Y : ℝ} (hY : 0 ≤ Y) (N : ℝ)
    (x y : ℕ → ℂ) {c : ℂ} (hc : ‖c‖ = 1) (j : D.MaassIdx) :
    excTerm D Y N (x + c • y) j ≤ 2 * excTerm D Y N x j + 2 * excTerm D Y N y j := by
  unfold excTerm
  split_ifs
  · rw [lin_combo]
    have := norm_sq_add_le (∑ n ∈ dyadic N, x n * D.ρ j 1 n)
      (c * ∑ n ∈ dyadic N, y n * D.ρ j 1 n)
    rw [norm_mul, hc, one_mul] at this
    have hYt : 0 ≤ Y ^ (2 * (D.κ j).im) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hYt]
  · simp

lemma l2_combo_le (N : ℝ) (x y : ℕ → ℂ) {c : ℂ} (hc : ‖c‖ = 1) :
    ∑ n ∈ dyadic N, ‖(x + c • y) n‖ ^ 2 ≤
      2 * ∑ n ∈ dyadic N, ‖x n‖ ^ 2 + 2 * ∑ n ∈ dyadic N, ‖y n‖ ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  have := norm_sq_add_le (x n) (c * y n)
  rw [norm_mul, hc, one_mul] at this
  simpa using this

end Goldbach1745928.V7.Spectral
