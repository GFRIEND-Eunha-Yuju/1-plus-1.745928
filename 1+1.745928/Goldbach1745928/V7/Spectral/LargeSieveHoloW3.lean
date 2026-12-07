import Goldbach1745928.V7.Spectral.LargeSieveHoloW
import Goldbach1745928.V7.Spectral.LargeSieveBesselInt

/-!
# Holomorphic strong large sieve: real integral form of `J_{k-1}` (owner: yuju)

For even `k ≥ 2` (`ℓ = k - 1` odd):
`(-1)^{k/2} J_{k-1}(x) = -(2/π) ∫_0^{π/2} sin(x cos v) cos((k-1)v) dv`,
hence `holoKer S w x = -(2/π) ∫_0^{π/2} sin(x cos v) g(v) dv`,
`g(v) = ∑_{k∈S} w_k (k-1) cos((k-1)v)`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

namespace HoloW

/-- The integrand of Bessel's integral. -/
def bE (ℓ : ℕ) (x u : ℝ) : ℂ := Complex.exp (I * ((x * Real.sin u - ℓ * u : ℝ) : ℂ))

lemma bE_cont (ℓ : ℕ) (x : ℝ) : Continuous (bE ℓ x) := by unfold bE; fun_prop

lemma bE_ii (ℓ : ℕ) (x a b : ℝ) : IntervalIntegrable (bE ℓ x) MeasureTheory.volume a b :=
  (bE_cont ℓ x).intervalIntegrable a b

lemma exp_I_real (y : ℝ) : Complex.exp (I * (y : ℂ)) = (Real.cos y : ℂ) + I * (Real.sin y : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

/-- The four quarter-turn values. -/
lemma bE_four (ℓ : ℕ) (hℓ : Odd ℓ) (x v : ℝ) :
    bE ℓ x (Real.pi / 2 - v) + bE ℓ x (Real.pi / 2 + v) + bE ℓ x (-(Real.pi / 2) + v) +
      bE ℓ x (-(Real.pi / 2) - v) =
      4 * I * (-I) ^ ℓ * ((Real.cos (ℓ * v) : ℝ) : ℂ) * ((Real.sin (x * Real.cos v) : ℝ) : ℂ) := by
  obtain ⟨j, rfl⟩ := hℓ
  unfold bE
  have s1 : Real.sin (Real.pi / 2 - v) = Real.cos v := Real.sin_pi_div_two_sub v
  have s2 : Real.sin (Real.pi / 2 + v) = Real.cos v := by
    rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have s3 : Real.sin (-(Real.pi / 2) + v) = -Real.cos v := by
    rw [Real.sin_add, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  have s4 : Real.sin (-(Real.pi / 2) - v) = -Real.cos v := by
    rw [Real.sin_sub, Real.sin_neg, Real.cos_neg, Real.sin_pi_div_two, Real.cos_pi_div_two]; ring
  rw [s1, s2, s3, s4]
  set ℓ := 2 * j + 1 with hℓ
  have e1 : ∀ y z : ℝ, Complex.exp (I * ((x * y - ℓ * z : ℝ) : ℂ)) =
      Complex.exp (I * ((x * y : ℝ) : ℂ)) * Complex.exp (I * ((-(ℓ * z) : ℝ) : ℂ)) := by
    intro y z; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have e2 : ∀ a b : ℝ, Complex.exp (I * ((-(ℓ * (a + b))) : ℝ)) =
      Complex.exp (I * ((-(ℓ * a)) : ℝ)) * Complex.exp (I * ((-(ℓ * b)) : ℝ)) := by
    intro a b; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hP : Complex.exp (I * ((-(ℓ * (Real.pi / 2))) : ℝ)) = (-I) ^ ℓ := by
    have : Complex.exp (-(Real.pi / 2 * I)) = -I := by
      rw [Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
    calc _ = Complex.exp (ℓ * (-(Real.pi / 2 * I))) := by congr 1; push_cast; ring
      _ = Complex.exp (-(Real.pi / 2 * I)) ^ ℓ := Complex.exp_nat_mul _ _
      _ = (-I) ^ ℓ := by rw [this]
  have hP' : Complex.exp (I * ((-(ℓ * (-(Real.pi / 2)))) : ℝ)) = I ^ ℓ := by
    calc _ = Complex.exp (ℓ * (Real.pi / 2 * I)) := by congr 1; push_cast; ring
      _ = Complex.exp (Real.pi / 2 * I) ^ ℓ := Complex.exp_nat_mul _ _
      _ = I ^ ℓ := by rw [Complex.exp_pi_div_two_mul_I]
  rw [show Real.pi / 2 - v = Real.pi / 2 + -v by ring,
    show -(Real.pi / 2) - v = -(Real.pi / 2) + -v by ring]
  simp only [e1, e2, hP, hP', exp_I_real]
  have hI : (-I) ^ ℓ = -I ^ ℓ := by rw [hℓ, neg_pow, pow_succ, pow_mul]; norm_num
  rw [hI]
  simp only [Real.cos_neg, Real.sin_neg, mul_neg, neg_neg, Complex.ofReal_neg]
  ring

lemma bE_integral (ℓ : ℕ) (hℓ : Odd ℓ) (x : ℝ) :
    ∫ u in (-Real.pi)..Real.pi, bE ℓ x u =
      4 * I * (-I) ^ ℓ * ∫ v in (0 : ℝ)..(Real.pi / 2),
        ((Real.cos (ℓ * v) : ℝ) : ℂ) * ((Real.sin (x * Real.cos v) : ℝ) : ℂ) := by
  have h1 : ∫ v in (0 : ℝ)..(Real.pi / 2), bE ℓ x (Real.pi / 2 - v) =
      ∫ u in (0 : ℝ)..(Real.pi / 2), bE ℓ x u := by
    rw [intervalIntegral.integral_comp_sub_left (bE ℓ x)]; norm_num
  have h2 : ∫ v in (0 : ℝ)..(Real.pi / 2), bE ℓ x (Real.pi / 2 + v) =
      ∫ u in (Real.pi / 2)..Real.pi, bE ℓ x u := by
    rw [intervalIntegral.integral_comp_add_left (bE ℓ x)]; congr 1 <;> ring
  have h3 : ∫ v in (0 : ℝ)..(Real.pi / 2), bE ℓ x (-(Real.pi / 2) + v) =
      ∫ u in (-(Real.pi / 2))..0, bE ℓ x u := by
    rw [intervalIntegral.integral_comp_add_left (bE ℓ x)]; congr 1 <;> ring
  have h4 : ∫ v in (0 : ℝ)..(Real.pi / 2), bE ℓ x (-(Real.pi / 2) - v) =
      ∫ u in (-Real.pi)..(-(Real.pi / 2)), bE ℓ x u := by
    rw [intervalIntegral.integral_comp_sub_left (bE ℓ x)]; congr 1 <;> ring
  have hii : ∀ (f : ℝ → ℝ), Continuous f → IntervalIntegrable (fun v => bE ℓ x (f v))
      MeasureTheory.volume 0 (Real.pi / 2) := fun f hf =>
    ((bE_cont ℓ x).comp hf).intervalIntegrable _ _
  have hsum : ∫ u in (-Real.pi)..Real.pi, bE ℓ x u =
      ∫ v in (0 : ℝ)..(Real.pi / 2), (bE ℓ x (Real.pi / 2 - v) + bE ℓ x (Real.pi / 2 + v) +
        bE ℓ x (-(Real.pi / 2) + v) + bE ℓ x (-(Real.pi / 2) - v)) := by
    rw [intervalIntegral.integral_add (((hii _ (by fun_prop)).add (hii _ (by fun_prop))).add
        (hii _ (by fun_prop))) (hii _ (by fun_prop)),
      intervalIntegral.integral_add ((hii _ (by fun_prop)).add (hii _ (by fun_prop)))
        (hii _ (by fun_prop)),
      intervalIntegral.integral_add (hii _ (by fun_prop)) (hii _ (by fun_prop)), h1, h2, h3, h4]
    rw [← intervalIntegral.integral_add_adjacent_intervals (bE_ii ℓ x (-Real.pi) (-(Real.pi / 2)))
      (bE_ii ℓ x (-(Real.pi / 2)) Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (bE_ii ℓ x (-(Real.pi / 2)) 0)
      (bE_ii ℓ x 0 Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (bE_ii ℓ x 0 (Real.pi / 2))
      (bE_ii ℓ x (Real.pi / 2) Real.pi)]
    ring
  rw [hsum, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  rw [bE_four ℓ hℓ x v]; ring

/-- **Real form of `J_{k-1}`** for even `k ≥ 2`. -/
theorem besselJ_even_real (k : ℕ) (hk : Even k) (hk2 : 2 ≤ k) (x : ℝ) :
    (-1 : ℂ) ^ (k / 2) * besselJ ((k : ℂ) - 1) x =
      -(2 / Real.pi : ℂ) * ∫ v in (0 : ℝ)..(Real.pi / 2),
        ((Real.cos (((k - 1 : ℕ) : ℝ) * v) : ℝ) : ℂ) * ((Real.sin (x * Real.cos v) : ℝ) : ℂ) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 2 := ⟨k / 2 - 1, by obtain ⟨r, hr⟩ := hk; omega⟩
  have e : ((((2 * j + 2 : ℕ) : ℂ)) - 1) = (((2 * j + 1 : ℕ) : ℕ) : ℂ) := by push_cast; ring
  have hodd : Odd (2 * j + 1) := ⟨j, rfl⟩
  rw [e, besselJ_nat_integral, show (2 * j + 2 - 1 : ℕ) = 2 * j + 1 by omega]
  have := bE_integral (2 * j + 1) hodd x
  unfold bE at this
  rw [this, show (2 * j + 2) / 2 = j + 1 by omega]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hI : (-I) ^ (2 * j + 1) * (-1 : ℂ) ^ (j + 1) = I := by
    have h2 : (-I) ^ 2 = -1 := by rw [neg_sq, Complex.I_sq]
    rw [pow_succ, pow_mul, h2, pow_succ]
    calc (-1 : ℂ) ^ j * -I * ((-1) ^ j * -1) = I * ((-1) ^ j * (-1) ^ j) := by ring
      _ = I := by rw [← mul_pow]; norm_num
  set Q := ∫ v in (0 : ℝ)..(Real.pi / 2),
        ((Real.cos (((2 * j + 1 : ℕ) : ℝ) * v) : ℝ) : ℂ) * ((Real.sin (x * Real.cos v) : ℝ) : ℂ)
  calc (-1 : ℂ) ^ (j + 1) * (1 / (2 * Real.pi) * (4 * I * (-I) ^ (2 * j + 1) * Q))
      = 2 * I * ((-I) ^ (2 * j + 1) * (-1) ^ (j + 1)) * Q / Real.pi := by field_simp; ring
    _ = -(2 / Real.pi) * Q := by rw [hI]; field_simp; rw [Complex.I_sq]; ring

end HoloW

open HoloW

/-- The cosine polynomial of the weighted kernel. -/
def holoG (S : Finset ℕ) (w : ℕ → ℝ) (v : ℝ) : ℝ :=
  ∑ k ∈ S, w k * ((k - 1 : ℕ) : ℝ) * Real.cos (((k - 1 : ℕ) : ℝ) * v)

lemma holoG_cont (S : Finset ℕ) (w : ℕ → ℝ) : Continuous (holoG S w) := by
  unfold holoG; fun_prop

/-- **Real form of the weighted kernel.** -/
theorem holoKer_real (S : Finset ℕ) (hS : ∀ k ∈ S, Even k ∧ 2 ≤ k) (w : ℕ → ℝ) (x : ℝ) :
    holoKer S w x = -(2 / Real.pi : ℂ) * ∫ v in (0 : ℝ)..(Real.pi / 2),
      ((Real.sin (x * Real.cos v) * holoG S w v : ℝ) : ℂ) := by
  unfold holoKer holoG
  rw [Finset.sum_congr rfl fun k hk => by rw [besselJ_even_real k (hS k hk).1 (hS k hk).2 x]]
  have hint : ∫ v in (0 : ℝ)..(Real.pi / 2), ((Real.sin (x * Real.cos v) *
      ∑ k ∈ S, w k * ((k - 1 : ℕ) : ℝ) * Real.cos (((k - 1 : ℕ) : ℝ) * v) : ℝ) : ℂ) =
      ∑ k ∈ S, (((w k * ((k - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(Real.pi / 2),
        ((Real.cos (((k - 1 : ℕ) : ℝ) * v) : ℝ) : ℂ) * ((Real.sin (x * Real.cos v) : ℝ) : ℂ) := by
    simp_rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun k _ => by
      apply Continuous.intervalIntegrable; fun_prop]
    refine intervalIntegral.integral_congr fun v _ => ?_
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hint, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

end Goldbach1745928.V7.Spectral
