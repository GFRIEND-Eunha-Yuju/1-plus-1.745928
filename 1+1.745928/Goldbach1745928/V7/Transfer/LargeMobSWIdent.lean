import Goldbach1745928.V7.Transfer.LargeMobSWCore

/-!
# The identity `μχ · log = -(μχ) * (vonMangoldtχ)` in summed form
-/

open Finset
open scoped ArithmeticFunction.Moebius
  ArithmeticFunction.zeta

namespace Goldbach1745928.V7.Transfer.MobSW

open ArithmeticFunction

/-- `μ(n) χ(n)`. -/
noncomputable def muChi {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (μ n : ℂ) * χ n

/-- `vonMangoldt(n) χ(n)`. -/
noncomputable def lamChi {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (vonMangoldt n : ℂ) * χ n

theorem moebius_conv_vonMangoldt (n : ℕ) :
    ((μ : ArithmeticFunction ℝ) * vonMangoldt) n = -((μ n : ℝ) * Real.log n) := by
  let L : ArithmeticFunction ℝ := pmul (μ : ArithmeticFunction ℝ) log
  have h1 : L * ζ = -vonMangoldt := by
    ext m
    rw [coe_mul_zeta_apply]
    simp only [L, pmul_apply, log_apply, intCoe_apply, ArithmeticFunction.neg_apply]
    exact sum_moebius_mul_log_eq
  have h2 : L = -(vonMangoldt * (μ : ArithmeticFunction ℝ)) := by
    calc L = L * ((ζ : ArithmeticFunction ℝ) * μ) := by rw [coe_zeta_mul_coe_moebius, mul_one]
      _ = (L * ζ) * μ := by rw [mul_assoc]
      _ = _ := by
        rw [h1]; ext m; simp only [ArithmeticFunction.neg_apply, mul_apply, neg_mul, Finset.sum_neg_distrib]
  have h3 := congrArg (fun F : ArithmeticFunction ℝ => F n) h2
  simp only [L, pmul_apply, log_apply, intCoe_apply, ArithmeticFunction.neg_apply] at h3
  rw [mul_comm, h3, neg_neg]

theorem muChi_conv (q : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) (_hn : 0 < n) :
    ∑ p ∈ n.divisorsAntidiagonal, muChi χ p.1 * lamChi χ p.2 =
      -(muChi χ n * (Real.log n : ℂ)) := by
  have h := moebius_conv_vonMangoldt n
  rw [mul_apply] at h
  have h' := congrArg (fun r : ℝ => (r : ℂ) * χ n) h
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg, Finset.sum_mul] at h'
  unfold muChi lamChi
  calc ∑ p ∈ n.divisorsAntidiagonal, (μ p.1 : ℂ) * χ p.1 * ((vonMangoldt p.2 : ℂ) * χ p.2)
      = ∑ p ∈ n.divisorsAntidiagonal,
          (((μ : ArithmeticFunction ℝ) p.1 : ℝ) : ℂ) * (vonMangoldt p.2 : ℂ) * χ n := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Nat.mem_divisorsAntidiagonal] at hp
        rw [← hp.1]; push_cast; rw [map_mul]; simp only [intCoe_apply]; push_cast; ring
    _ = _ := by rw [h']; push_cast; ring

/-- Summed identity: `∑ μχ(n) log n = -∑_d μχ(d) ψ(x/d, χ)`. -/
theorem muChi_log_sum (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℕ) :
    ∑ n ∈ Ioc 0 x, muChi χ n * (Real.log n : ℂ) =
      -∑ d ∈ Ioc 0 x, muChi χ d * Mf (lamChi χ) (x / d) := by
  let F : ArithmeticFunction ℂ := ⟨muChi χ, by simp [muChi]⟩
  let G : ArithmeticFunction ℂ := ⟨lamChi χ, by simp [lamChi]⟩
  have h := sum_Ioc_mul_eq_sum_sum F G x
  have hFG : ∀ n ∈ Ioc 0 x, (F * G) n = -(muChi χ n * (Real.log n : ℂ)) := by
    intro n hn
    rw [mul_apply]
    exact muChi_conv q χ n (mem_Ioc.mp hn).1
  rw [Finset.sum_congr rfl hFG, Finset.sum_neg_distrib] at h
  rw [← neg_neg (∑ n ∈ Ioc 0 x, muChi χ n * (Real.log n : ℂ)), h]
  rfl

theorem norm_muChi_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ‖muChi χ n‖ ≤ 1 := by
  unfold muChi
  rw [norm_mul]
  have h1 : ‖(μ n : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
  exact mul_le_one₀ h1 (norm_nonneg _) (χ.norm_le_one _)

theorem norm_lamChi_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖lamChi χ n‖ ≤ Real.log n := by
  unfold lamChi
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  exact mul_le_of_le_one_right vonMangoldt_nonneg (χ.norm_le_one _) |>.trans vonMangoldt_le_log

end Goldbach1745928.V7.Transfer.MobSW
