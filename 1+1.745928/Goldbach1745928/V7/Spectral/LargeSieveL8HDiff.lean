import Goldbach1745928.V7.Spectral.LargeSieveL8HInt

/-!
# L8g: bounds for `D(u)` (owner: spec3)

* `Dsum_eq_sub`: `D(u) = Σ_F(cosh u) − Σ_F(1)` (cosine forms).
* `Dsum_eq_integral`: `D(u) = −∫_1^{cosh u} T_F(s) ds` (`∂_θ cos(xθ) = −x sin(xθ)`).
* `Dsum_le_small`: `‖T_F(s)‖ ≤ B` on `[1,2]`, `cosh u ≤ 2` ⇒ `‖D(u)‖ ≤ B (cosh u − 1)`.
-/

open Real MeasureTheory Set Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral.L8

/-- The cosine form `Σ_F(θ)`. -/
noncomputable def Sig (q : ℕ) (σ : SL2R) (N : ℝ) (a : ℕ → ℂ) (F : Finset (modulusSet q σ σ))
    (θ : ℝ) : ℂ :=
  ∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
    ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * cosW θ m n γ)

/-- The derivative form `T_F(s)`. -/
noncomputable def TF (q : ℕ) (σ : SL2R) (N : ℝ) (a : ℕ → ℂ) (F : Finset (modulusSet q σ σ))
    (s : ℝ) : ℂ :=
  ∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
    ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * xsW s m n γ)

lemma Dsum_eq_sub (q : ℕ) (σ : SL2R) (N : ℝ) (a : ℕ → ℂ) (F : Finset (modulusSet q σ σ))
    (u : ℝ) : Dsum q σ N a F u = Sig q σ N a F (Real.cosh u) - Sig q σ N a F 1 := by
  unfold Dsum Sig
  simp only [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr rfl fun n _ => ?_
  ring

lemma cos_sub_eq_integral (x θ : ℝ) :
    Real.cos (x * θ) - Real.cos x = -∫ s in (1 : ℝ)..θ, x * Real.sin (s * x) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => -Real.cos (s * x)) (f' := fun s => x * Real.sin (s * x)) (a := 1) (b := θ)
    (fun s _ => by
      have h1 : HasDerivAt (fun s => -Real.cos (s * x)) (-(-Real.sin (s * x) * x)) s :=
        (hasDerivAt_mul_const x).cos.neg
      exact h1.congr_deriv (by ring))
    ((continuous_const.mul (Real.continuous_sin.comp
      (continuous_id.mul continuous_const))).intervalIntegrable _ _)
  rw [h]
  simp only [one_mul]
  rw [mul_comm θ x]
  ring

lemma continuous_xsW (m n : ℤ) (γ : ℝ) : Continuous (fun s => xsW s m n γ) := by
  unfold xsW
  exact Complex.continuous_ofReal.comp (continuous_const.mul
    (Real.continuous_sin.comp (continuous_id.mul continuous_const)))

lemma cosW_sub_eq_integral (θ : ℝ) (m n : ℤ) (γ : ℝ) :
    cosW θ m n γ - cosW 1 m n γ = -∫ s in (1 : ℝ)..θ, xsW s m n γ := by
  unfold cosW xsW
  rw [intervalIntegral.integral_ofReal, ← Complex.ofReal_neg, ← cos_sub_eq_integral, mul_one]
  push_cast
  ring

lemma Sig_sub_eq_integral (q : ℕ) (σ : SL2R) (N : ℝ) (a : ℕ → ℂ)
    (F : Finset (modulusSet q σ σ)) (θ : ℝ) :
    Sig q σ N a F θ - Sig q σ N a F 1 = -∫ s in (1 : ℝ)..θ, TF q σ N a F s := by
  have hc : ∀ (γ : modulusSet q σ σ) (m n : ℕ), Continuous
      (fun s => conj (a m) * a n * ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) *
        kloostermanSum q σ σ m n γ * xsW s m n γ)) := fun γ m n =>
    continuous_const.mul (continuous_const.mul (continuous_xsW _ _ _))
  unfold TF Sig
  rw [intervalIntegral.integral_finsetSum (f := fun (γ : modulusSet q σ σ) s =>
      ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) *
        kloostermanSum q σ σ m n γ * xsW s m n γ))
    fun γ _ => (continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ =>
      hc γ m n).intervalIntegrable _ _]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [intervalIntegral.integral_finsetSum (f := fun (m : ℕ) s =>
      ∑ n ∈ dyadic N, conj (a m) * a n * ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) *
        kloostermanSum q σ σ m n γ * xsW s m n γ))
    fun m _ => (continuous_finsetSum _ fun n _ => hc γ m n).intervalIntegrable _ _]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_finsetSum (f := fun (n : ℕ) s =>
      conj (a m) * a n * ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) *
        kloostermanSum q σ σ m n γ * xsW s m n γ))
    fun n _ => (hc γ m n).intervalIntegrable _ _]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have := cosW_sub_eq_integral θ m n γ
  linear_combination (conj (a m) * a n * ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) *
    kloostermanSum q σ σ m n γ)) * this

lemma Dsum_le_small (q : ℕ) (σ : SL2R) (N : ℝ) (a : ℕ → ℂ) (F : Finset (modulusSet q σ σ))
    (B : ℝ) (hB : ∀ s, 1 ≤ s → s ≤ 2 → ‖TF q σ N a F s‖ ≤ B) {u : ℝ} (hu : Real.cosh u ≤ 2) :
    ‖Dsum q σ N a F u‖ ≤ B * (Real.cosh u - 1) := by
  rw [Dsum_eq_sub, Sig_sub_eq_integral, norm_neg]
  have h1 := Real.one_le_cosh u
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_).trans
    (le_of_eq (by rw [abs_of_nonneg (by linarith)]))
  rw [Set.uIoc_of_le h1] at hs
  exact hB s hs.1.le (hs.2.trans hu)

end Goldbach1745928.V7.Spectral.L8
