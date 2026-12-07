import Goldbach1745928.V7.Spectral.LargeSieveHoloRed

/-!
# Bessel's integral for integer order (owner: spec1) — PROVED

`J_ℓ(x) = (1/2π) ∫_{-π}^{π} e^{i(x sin u − ℓu)} du` for `ℓ ∈ ℕ`, from the power series
`besselJ` (Watson 2.2).  Proof idea: expand `e^{ix sin u} = ∑_p (ix)^p sin^p u / p!`
(uniformly convergent, swap with the integral), and
`(1/2π)∫_{-π}^{π} sin^p u e^{-iℓu} du = 2^{-p} (-i)^ℓ · C(p, (p−ℓ)/2) (−1)^{(p−ℓ)/2}`
for `p ≡ ℓ (2)`, `p ≥ ℓ`, else `0` (binomial expansion of `sin u = (e^{iu} − e^{-iu})/2i`).
-/

noncomputable section

open Complex

namespace Goldbach1745928.V7.Spectral

namespace BesselInt

lemma hasSum_cexp (w : ℂ) : HasSum (fun n : ℕ => w ^ n / (n.factorial : ℂ)) (Complex.exp w) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.expSeries_div_hasSum_exp w

lemma summable_norm_pow_div (w : ℂ) :
    Summable (fun n : ℕ => ‖w ^ n / (n.factorial : ℂ)‖) := by
  refine (Real.summable_pow_div_factorial ‖w‖).congr fun n => ?_
  rw [norm_div, norm_pow, Complex.norm_natCast]

lemma integral_cexp_int (m : ℤ) :
    ∫ u in (-Real.pi)..Real.pi, Complex.exp (I * (m : ℂ) * (u : ℂ)) =
      if m = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
    ring
  · have hc : I * (m : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (by exact_mod_cast hm)
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (I * (m : ℂ) * ((Real.pi : ℝ) : ℂ)) =
        Complex.exp (I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ)) := by
      have h2 := Complex.exp_int_mul_two_pi_mul_I m
      calc Complex.exp (I * (m : ℂ) * ((Real.pi : ℝ) : ℂ))
          = Complex.exp (I * (m : ℂ) * ((-Real.pi : ℝ) : ℂ) + m * (2 * Real.pi * I)) := by
            congr 1; push_cast; ring
        _ = _ := by rw [Complex.exp_add, h2, mul_one]
    rw [this, sub_self, zero_div]

end BesselInt

open BesselInt in
theorem besselJ_nat_integral (ℓ : ℕ) (x : ℝ) :
    besselJ (ℓ : ℂ) x = (1 / (2 * Real.pi) : ℂ) *
      ∫ u in (-Real.pi)..Real.pi, Complex.exp (I * ((x * Real.sin u - ℓ * u : ℝ) : ℂ)) := by
  set z : ℂ := (x : ℂ) / 2 with hz
  let c : ℕ × ℕ → ℂ := fun p => z ^ p.1 / (p.1.factorial : ℂ) * ((-z) ^ p.2 / (p.2.factorial : ℂ))
  let e : ℕ × ℕ → ℤ := fun p => (p.1 : ℤ) - p.2 - ℓ
  let F : ℕ × ℕ → ℝ → ℂ := fun p u => c p * Complex.exp (I * (e p : ℂ) * (u : ℂ))
  have hcs : Summable (fun p => ‖c p‖) := by
    have := Summable.mul_norm (f := fun n : ℕ => z ^ n / (n.factorial : ℂ))
      (g := fun n : ℕ => (-z) ^ n / (n.factorial : ℂ))
      (summable_norm_pow_div z) (summable_norm_pow_div (-z))
    exact this
  have hnormF : ∀ p u, ‖F p u‖ = ‖c p‖ := by
    intro p u
    simp only [F, norm_mul, Complex.norm_exp]
    simp
  have hpt : ∀ u : ℝ, HasSum (fun p => F p u)
      (Complex.exp (I * ((x * Real.sin u - ℓ * u : ℝ) : ℂ))) := by
    intro u
    have h := ((hasSum_cexp (z * Complex.exp (I * u))).mul
      (hasSum_cexp (-z * Complex.exp (-(I * u))))
      (summable_mul_of_summable_norm
        (f := fun n : ℕ => (z * Complex.exp (I * u)) ^ n / (n.factorial : ℂ))
        (g := fun n : ℕ => (-z * Complex.exp (-(I * u))) ^ n / (n.factorial : ℂ))
        (summable_norm_pow_div _) (summable_norm_pow_div _))).mul_right (Complex.exp (-(I * ℓ * u)))
    have key : (fun p => F p u) = fun i : ℕ × ℕ =>
        (z * Complex.exp (I * u)) ^ i.1 / (i.1.factorial : ℂ) *
          ((-z * Complex.exp (-(I * u))) ^ i.2 / (i.2.factorial : ℂ)) *
            Complex.exp (-(I * ℓ * u)) := by
      funext p
      simp only [F, c, e, mul_pow, ← Complex.exp_nat_mul]
      have : Complex.exp (I * (((p.1 : ℤ) - p.2 - ℓ : ℤ) : ℂ) * (u : ℂ)) =
          Complex.exp (p.1 * (I * u)) * Complex.exp (p.2 * -(I * u)) *
            Complex.exp (-(I * ℓ * u)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [this]; ring
    have key2 : Complex.exp (I * ((x * Real.sin u - ℓ * u : ℝ) : ℂ)) =
        Complex.exp (z * Complex.exp (I * u)) * Complex.exp (-z * Complex.exp (-(I * u))) *
          Complex.exp (-(I * ℓ * u)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      rw [Complex.sin, hz]
      have e1 : Complex.exp (-(u : ℂ) * I) = Complex.exp (-(I * u)) := by ring_nf
      have e2 : Complex.exp ((u : ℂ) * I) = Complex.exp (I * u) := by ring_nf
      rw [e1, e2]
      linear_combination (x : ℂ) * (Complex.exp (-(I * u)) - Complex.exp (I * u)) / 2 * I_sq
    rw [key, key2]
    exact h
  have hint : HasSum (fun p => ∫ u in (-Real.pi)..Real.pi, F p u)
      (∫ u in (-Real.pi)..Real.pi, Complex.exp (I * ((x * Real.sin u - ℓ * u : ℝ) : ℂ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun p _ => ‖c p‖)
      (fun p => ?_) (fun p => ?_) ?_ ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · exact Filter.Eventually.of_forall fun u _ => (hnormF p u).le
    · exact Filter.Eventually.of_forall fun u _ => hcs
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun u _ => hpt u
  have hint2 : ∀ p, (∫ u in (-Real.pi)..Real.pi, F p u) =
      c p * (if e p = 0 then (2 * Real.pi : ℂ) else 0) := by
    intro p
    simp only [F]
    rw [intervalIntegral.integral_const_mul, integral_cexp_int]
  simp_rw [hint2] at hint
  let g : ℕ → ℕ × ℕ := fun k => (k + ℓ, k)
  have hg : Function.Injective g := fun a b h => by simpa [g] using congrArg Prod.snd h
  have hsupp : ∀ p ∉ Set.range g, c p * (if e p = 0 then (2 * Real.pi : ℂ) else 0) = 0 := by
    intro p hp
    have : e p ≠ 0 := by
      intro h
      apply hp
      refine ⟨p.2, ?_⟩
      simp only [e] at h
      ext
      · simp only [g]; omega
      · rfl
    simp [this]
  have hk := (hg.hasSum_iff hsupp).mpr hint
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [← hk.tsum_eq, ← tsum_mul_left, besselJ]
  congr 1
  funext k
  have he : e (g k) = 0 := by simp [e, g]
  simp only [Function.comp_apply, he, if_true, c, g]
  have h1 : (2 * (k : ℂ) + (ℓ : ℂ)) = ((2 * k + ℓ : ℕ) : ℂ) := by push_cast; ring
  have h2 : (k : ℂ) + (ℓ : ℂ) + 1 = ((k + ℓ : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [h1, Complex.cpow_natCast, h2, Complex.Gamma_nat_eq_factorial]
  have hx : ((x / 2 : ℝ) : ℂ) = z := by rw [hz]; push_cast; ring
  rw [hx]
  field_simp
  ring_nf

end Goldbach1745928.V7.Spectral
