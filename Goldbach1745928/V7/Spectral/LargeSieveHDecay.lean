import Goldbach1745928.V7.Spectral.LargeSieveKSDef
import Goldbach1745928.V7.Spectral.LargeSieveHDecayAux

/-!
# Decay of the Mehler–Sonine density `H_K` (owner: spec1)

`‖H_K(u)‖ ≤ C K² e^{-5u/2}` for `u ≥ 0`, `K ≥ 1`, by shifting the `t`-contour of
`∫ g(t) e^{2itu} dt` (`g(t) = h_K(t) t tanh(πt)` even) to `Im t = 5/4`.
-/

noncomputable section

open Complex

namespace Goldbach1745928.V7.Spectral

lemma integral_gauss_K (K : ℝ) (hK : 0 < K) :
    ∫ t : ℝ, Real.exp (-(1 / K ^ 2) * t ^ 2) = Real.sqrt Real.pi * K := by
  rw [integral_gaussian]
  rw [show Real.pi / (1 / K ^ 2) = Real.pi * K ^ 2 by field_simp,
    Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hK.le]

theorem ksH_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℝ, 1 ≤ K → ∀ u : ℝ, 0 ≤ u →
    ‖ksH K u‖ ≤ C * K ^ 2 * Real.exp (-(5 / 2) * u) := by
  set gaussC : ℝ := ∫ u : ℝ, |u| * Real.exp (-(1 / 1 ^ 2) * u ^ 2) with hgC
  have hg : 0 ≤ gaussC := by
    exact MeasureTheory.integral_nonneg fun u => by positivity
  refine ⟨Real.exp (25 / 16) * (gaussC + 5 / 4 * Real.sqrt Real.pi), by positivity, ?_⟩
  intro K hK u hu
  have hK0 : 0 < K := by linarith
  rw [ksH_eq_integral_ksF K u hK, ksF_shift K u hK hu]
  have hmaj := (integrable_ksMaj K hK0).const_mul
    (Real.exp (25 / 16) * Real.exp (-(2 * (5 / 4 : ℝ) * u)))
  refine (MeasureTheory.norm_integral_le_of_norm_le hmaj
    (Filter.Eventually.of_forall fun t =>
      norm_ksF_line_le K u (5 / 4) hK t (Or.inr rfl))).trans ?_
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_add (integrable_abs_gauss K hK0)
    ((integrable_exp_neg_mul_sq (b := 1 / K ^ 2) (by positivity)).const_mul _),
    MeasureTheory.integral_const_mul, integral_abs_gauss K hK0, integral_gauss_K K hK0]
  rw [show -(2 * (5 / 4 : ℝ) * u) = -(5 / 2) * u by ring]
  have hKK : K ≤ K ^ 2 := by nlinarith
  have hE := Real.exp_pos (25 / 16)
  have hE' := Real.exp_pos (-(5 / 2) * u)
  have hs := Real.sqrt_nonneg Real.pi
  have : K ^ 2 * gaussC + 5 / 4 * (Real.sqrt Real.pi * K) ≤
      (gaussC + 5 / 4 * Real.sqrt Real.pi) * K ^ 2 := by nlinarith
  calc Real.exp (25 / 16) * Real.exp (-(5 / 2) * u) *
        (K ^ 2 * gaussC + 5 / 4 * (Real.sqrt Real.pi * K))
      ≤ Real.exp (25 / 16) * Real.exp (-(5 / 2) * u) *
        ((gaussC + 5 / 4 * Real.sqrt Real.pi) * K ^ 2) := by gcongr
    _ = _ := by ring

theorem ksH_continuous (K : ℝ) (hK : 1 ≤ K) : Continuous (ksH K) := by
  have hK0 : 0 < K := by linarith
  unfold ksH
  refine MeasureTheory.continuous_of_dominated (bound := fun t : ℝ =>
    Real.exp (25 / 16) * (|t| * Real.exp (-(1 / K ^ 2) * t ^ 2))) ?_ ?_
    ((integrable_abs_gauss K hK0).const_mul _) ?_
  · intro u
    simp_rw [ksH_integrand_eq]
    have hc : Continuous (fun t : ℝ => ksF K u t) := by
      simpa using continuous_ksF_line K u 0 le_rfl (by norm_num)
    have hc' : Continuous (fun t : ℝ => ksF K u ((-t : ℝ) : ℂ)) :=
      hc.comp continuous_neg
    exact ((hc.add hc').div_const 2).aestronglyMeasurable
  · intro u
    refine Filter.Eventually.of_forall fun t => ?_
    have h0 : ((t : ℂ)).im ^ 2 ≤ 25 / 16 := by simp; norm_num
    have hk : ‖ksKernel K t‖ ≤ Real.exp (25 / 16) * Real.exp (-(1 / K ^ 2) * t ^ 2) := by
      unfold ksKernel
      rw [norm_mul]
      have := norm_ksGauss_le K hK t h0
      simp only [ofReal_re] at this
      calc ‖((t : ℂ) ^ 2 + 1 / 4) / ((t : ℂ) ^ 2 + 4)‖ * ‖Complex.exp (-((t : ℂ) ^ 2) / (K : ℂ) ^ 2)‖
          ≤ 1 * (Real.exp (25 / 16) * Real.exp (-(1 / K ^ 2) * t ^ 2)) := by
            gcongr
            exact norm_ratio_le t h0
        _ = _ := one_mul _
    have ht : |Real.tanh (Real.pi * t)| ≤ 1 := by
      rw [abs_le]; constructor
      · linarith [Real.neg_one_lt_tanh (Real.pi * t)]
      · linarith [Real.tanh_lt_one (Real.pi * t)]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have hcos := Real.abs_cos_le_one (2 * t * u)
    calc ‖ksKernel K t‖ * |t| * |Real.tanh (Real.pi * t)| * |Real.cos (2 * t * u)|
        ≤ (Real.exp (25 / 16) * Real.exp (-(1 / K ^ 2) * t ^ 2)) * |t| * 1 * 1 := by gcongr
      _ = _ := by ring
  · exact Filter.Eventually.of_forall fun t => by fun_prop

end Goldbach1745928.V7.Spectral
