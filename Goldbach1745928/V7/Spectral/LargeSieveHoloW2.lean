import Goldbach1745928.V7.Spectral.LargeSieveHoloW
import Goldbach1745928.V7.Spectral.LargeSieveBesselInt

/-!
# Holomorphic strong large sieve: integral form of the weighted kernel (owner: yuju)

`holoKer_integral`: `holoKer S w x = (1/2π) ∫_{-π}^{π} e^{ix sin u} P(u) du` with the
trigonometric polynomial `P(u) = ∑_{k∈S} w_k (k-1) (-1)^{k/2} e^{-i(k-1)u}`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

/-- The trigonometric polynomial of the weighted holomorphic kernel. -/
def holoPoly (S : Finset ℕ) (w : ℕ → ℝ) (u : ℝ) : ℂ :=
  ∑ k ∈ S, (((w k * ((k - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (k / 2) *
    Complex.exp (-(I * (((k - 1 : ℕ) : ℝ) * u : ℝ))))

lemma besselJ_sub_one (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    besselJ ((k : ℂ) - 1) x = (1 / (2 * Real.pi) : ℂ) *
      ∫ u in (-Real.pi)..Real.pi, Complex.exp (I * ((x * Real.sin u : ℝ) : ℂ)) *
        Complex.exp (-(I * (((k - 1 : ℕ) : ℝ) * u : ℝ))) := by
  have e : ((k : ℂ) - 1) = (((k - 1 : ℕ) : ℕ) : ℂ) := by rw [Nat.cast_sub hk]; simp
  rw [e, besselJ_nat_integral]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem holoKer_integral (S : Finset ℕ) (hS : ∀ k ∈ S, 1 ≤ k) (w : ℕ → ℝ) (x : ℝ) :
    holoKer S w x = (1 / (2 * Real.pi) : ℂ) *
      ∫ u in (-Real.pi)..Real.pi, Complex.exp (I * ((x * Real.sin u : ℝ) : ℂ)) *
        holoPoly S w u := by
  unfold holoKer holoPoly
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun k _ => by
    apply Continuous.intervalIntegrable; fun_prop]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [besselJ_sub_one k (hS k hk) x]
  have : ∀ u : ℝ, Complex.exp (I * ((x * Real.sin u : ℝ) : ℂ)) *
      ((((w k * ((k - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * ((-1 : ℂ) ^ (k / 2) *
        Complex.exp (-(I * (((k - 1 : ℕ) : ℝ) * u : ℝ))))) =
      ((((w k * ((k - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * (-1 : ℂ) ^ (k / 2)) *
        (Complex.exp (I * ((x * Real.sin u : ℝ) : ℂ)) *
          Complex.exp (-(I * (((k - 1 : ℕ) : ℝ) * u : ℝ)))) := fun u => by ring
  simp_rw [this, intervalIntegral.integral_const_mul]
  ring

end Goldbach1745928.V7.Spectral
