import Goldbach1745928.V7.Lichtman.Dispersion

/-!
# Lemma 4.7 (Weil route): discrete partial summation against `q⁻² Φ(1/q)`

`‖∑_{m<i≤n} f(i) i⁻² Φ(1/i)‖ ≤ P (2B + ℓ/(m+1)) / (m+1)²` when all partial sums of `f`
are `≤ P`, `‖Φ‖ ≤ B` and `Φ` is `ℓ`-Lipschitz. Also: `ψ̂₀` is bounded and Lipschitz.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

/-- Abel summation on `Ioc m n`. -/
theorem abel_Ioc (f G : ℕ → ℂ) (m : ℕ) : ∀ n, m ≤ n →
    ∑ i ∈ Ioc m n, f i * G i =
      (∑ i ∈ Ioc m n, f i) * G n -
        ∑ i ∈ Ico m n, (∑ j ∈ Ioc m i, f j) * (G (i + 1) - G i) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [Finset.sum_Ioc_succ_top hmn, Finset.sum_Ioc_succ_top hmn,
      Finset.sum_Ico_succ_top hmn, ih]
    ring

/-- Abel bound with a general weight. -/
theorem abel_Ioc_bound (f G : ℕ → ℂ) (m n : ℕ) (hmn : m < n) (P : ℝ)
    (hP : ∀ u, m ≤ u → u ≤ n → ‖∑ i ∈ Ioc m u, f i‖ ≤ P) :
    ‖∑ i ∈ Ioc m n, f i * G i‖ ≤
      P * (‖G n‖ + ∑ i ∈ Ico (m + 1) n, ‖G (i + 1) - G i‖) := by
  rw [abel_Ioc f G m n hmn.le, Finset.sum_eq_sum_Ico_succ_bot hmn]
  simp only [Finset.Ioc_self, Finset.sum_empty, zero_mul, zero_add]
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP m le_rfl hmn.le)
  refine (norm_sub_le _ _).trans ?_
  rw [mul_add, Finset.mul_sum]
  refine add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hP n hmn.le le_rfl) (norm_nonneg _)
  · rw [norm_mul]
    have hi' := Finset.mem_Ico.mp hi
    exact mul_le_mul_of_nonneg_right (hP i (by omega) hi'.2.le) (norm_nonneg _)

/-- The weight `i ↦ i⁻² Φ(1/i)`. -/
def qWeight (Φ : ℝ → ℂ) (i : ℕ) : ℂ := ((1 / (i : ℝ) ^ 2 : ℝ) : ℂ) * Φ (1 / (i : ℝ))

theorem qWeight_step {Φ : ℝ → ℂ} {B ℓ : ℝ} (hB : ∀ u, ‖Φ u‖ ≤ B)
    (hℓ : ∀ u v, ‖Φ u - Φ v‖ ≤ ℓ * |u - v|) {m i : ℕ} (hi : m + 1 ≤ i) :
    ‖qWeight Φ (i + 1) - qWeight Φ i‖ ≤
      B * (1 / (i : ℝ) ^ 2 - 1 / ((i + 1 : ℕ) : ℝ) ^ 2) +
        ℓ / ((m + 1 : ℕ) : ℝ) ^ 2 * (1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ)) := by
  have hi0 : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
  have hm : ((m + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast hi
  have hm0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hi1 : ((i + 1 : ℕ) : ℝ) = i + 1 := by push_cast; ring
  unfold qWeight
  set a : ℝ := 1 / (i : ℝ) ^ 2
  set a' : ℝ := 1 / ((i + 1 : ℕ) : ℝ) ^ 2
  have haa : a' ≤ a := by
    apply one_div_le_one_div_of_le (by positivity)
    rw [hi1]; nlinarith
  have hua : 1 / ((i + 1 : ℕ) : ℝ) ≤ 1 / (i : ℝ) := by
    apply one_div_le_one_div_of_le hi0; rw [hi1]; linarith
  have ha_le : a ≤ 1 / ((m + 1 : ℕ) : ℝ) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hm0.le hm 2)
  have hℓ0 : 0 ≤ ℓ := by
    have h := hℓ 1 0
    have : ‖Φ 1 - Φ 0‖ ≤ ℓ := by simpa using h
    exact (norm_nonneg _).trans this
  have e : (a' : ℂ) * Φ (1 / ((i + 1 : ℕ) : ℝ)) - (a : ℂ) * Φ (1 / (i : ℝ)) =
      ((a' - a : ℝ) : ℂ) * Φ (1 / ((i + 1 : ℕ) : ℝ)) +
        (a : ℂ) * (Φ (1 / ((i + 1 : ℕ) : ℝ)) - Φ (1 / (i : ℝ))) := by push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    have := hB (1 / ((i + 1 : ℕ) : ℝ))
    nlinarith [norm_nonneg (Φ (1 / ((i + 1 : ℕ) : ℝ)))]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h1 := hℓ (1 / ((i + 1 : ℕ) : ℝ)) (1 / (i : ℝ))
    rw [abs_of_nonpos (by linarith)] at h1
    have h2 : a * ‖Φ (1 / ((i + 1 : ℕ) : ℝ)) - Φ (1 / (i : ℝ))‖ ≤
        a * (ℓ * (1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    refine h2.trans ?_
    have hd : 0 ≤ 1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ) := by linarith
    calc a * (ℓ * (1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ)))
        ≤ (1 / ((m + 1 : ℕ) : ℝ) ^ 2) * (ℓ * (1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right ha_le (mul_nonneg hℓ0 hd)
      _ = _ := by ring

/-- **Partial summation against `qWeight`.** -/
theorem abel_qWeight (f : ℕ → ℂ) {Φ : ℝ → ℂ} {B ℓ : ℝ} (hB : ∀ u, ‖Φ u‖ ≤ B)
    (hℓ : ∀ u v, ‖Φ u - Φ v‖ ≤ ℓ * |u - v|) (m n : ℕ) (P : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ u, m ≤ u → u ≤ n → ‖∑ i ∈ Ioc m u, f i‖ ≤ P) :
    ‖∑ i ∈ Ioc m n, f i * qWeight Φ i‖ ≤
      P * (2 * B + ℓ / ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 2 := by
  have hm0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hℓ0 : 0 ≤ ℓ := by
    have : ‖Φ 1 - Φ 0‖ ≤ ℓ := by simpa using hℓ 1 0
    exact (norm_nonneg _).trans this
  rcases le_or_gt n m with hnm | hmn
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty, norm_zero]
    positivity
  refine (abel_Ioc_bound f _ m n hmn P hP).trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hP0
  have hn : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hmn
  have hn0 : (0 : ℝ) < n := by linarith
  have hGn : ‖qWeight Φ n‖ ≤ B / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    unfold qWeight
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc 1 / (n : ℝ) ^ 2 * ‖Φ (1 / n)‖ ≤ 1 / ((m + 1 : ℕ) : ℝ) ^ 2 * B := by
          apply mul_le_mul (one_div_le_one_div_of_le (by positivity)
            (pow_le_pow_left₀ hm0.le hn 2)) (hB _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (s := Ico (m + 1) n)
    (fun i hi => qWeight_step (m := m) hB hℓ (Finset.mem_Ico.mp hi).1)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have t1 := Finset.sum_Ico_sub (fun i : ℕ => -(1 / (i : ℝ) ^ 2)) (show m + 1 ≤ n by omega)
  have t2 := Finset.sum_Ico_sub (fun i : ℕ => -(1 / (i : ℝ))) (show m + 1 ≤ n by omega)
  simp only [neg_sub_neg] at t1 t2
  have t1' : ∑ i ∈ Ico (m + 1) n, (1 / (i : ℝ) ^ 2 - 1 / ((i + 1 : ℕ) : ℝ) ^ 2) =
      1 / ((m + 1 : ℕ) : ℝ) ^ 2 - 1 / (n : ℝ) ^ 2 := by
    rw [← t1]
  have t2' : ∑ i ∈ Ico (m + 1) n, (1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ)) =
      1 / ((m + 1 : ℕ) : ℝ) - 1 / (n : ℝ) := by
    rw [← t2]
  rw [t1', t2'] at hsum
  have e1 : 0 ≤ 1 / (n : ℝ) ^ 2 := by positivity
  have e2 : 0 ≤ 1 / (n : ℝ) := by positivity
  have key : B * (1 / ((m + 1 : ℕ) : ℝ) ^ 2 - 1 / (n : ℝ) ^ 2) +
      ℓ / ((m + 1 : ℕ) : ℝ) ^ 2 * (1 / ((m + 1 : ℕ) : ℝ) - 1 / (n : ℝ)) ≤
      B / ((m + 1 : ℕ) : ℝ) ^ 2 + ℓ / ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have : ℓ / ((m + 1 : ℕ) : ℝ) ^ 2 * (1 / ((m + 1 : ℕ) : ℝ) - 1 / (n : ℝ)) ≤
        ℓ / ((m + 1 : ℕ) : ℝ) ^ 2 * (1 / ((m + 1 : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : ℓ / ((m + 1 : ℕ) : ℝ) ^ 2 * (1 / ((m + 1 : ℕ) : ℝ)) =
        ℓ / ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 := by ring
    have h3 : B * (1 / ((m + 1 : ℕ) : ℝ) ^ 2 - 1 / (n : ℝ) ^ 2) ≤ B / ((m + 1 : ℕ) : ℝ) ^ 2 := by
      have := mul_nonneg hB0 e1; rw [mul_sub]; rw [div_eq_mul_one_div B]; linarith
    linarith
  have : (2 * B + ℓ / ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) ^ 2 =
      B / ((m + 1 : ℕ) : ℝ) ^ 2 +
        (B / ((m + 1 : ℕ) : ℝ) ^ 2 + ℓ / ((m + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by ring
  rw [this]
  linarith

open scoped FourierTransform in
/-- `ψ̂₀` is bounded and Lipschitz. -/
theorem psiHat_bounds : ∃ B ℓ : ℝ, 0 ≤ B ∧ 0 ≤ ℓ ∧ (∀ ξ, ‖psiHat ξ‖ ≤ B) ∧
    ∀ ξ η, ‖psiHat ξ - psiHat η‖ ≤ ℓ * |ξ - η| := by
  set φ := 𝓕 MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.dyadicCutoffSchwartz
  set ψ := SchwartzMap.derivCLM ℂ ℂ φ
  refine ⟨SchwartzMap.seminorm ℂ 0 0 φ, SchwartzMap.seminorm ℂ 0 0 ψ,
    apply_nonneg _ _, apply_nonneg _ _, fun ξ => SchwartzMap.norm_le_seminorm ℂ φ ξ,
    fun ξ η => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun t => φ t) (s := Set.univ)
    (x := η) (y := ξ) (C := SchwartzMap.seminorm ℂ 0 0 ψ)
    (fun t _ => φ.differentiable.differentiableAt)
    (fun t _ => by
      have := SchwartzMap.norm_le_seminorm ℂ ψ t
      rwa [SchwartzMap.derivCLM_apply] at this) convex_univ trivial trivial
  simpa [psiHat, Real.norm_eq_abs] using h

theorem norm_eC (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  rw [show (2 * (π : ℂ) * Complex.I * t) = ((2 * π * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem eC_add (s t : ℝ) : eC (s + t) = eC s * eC t := by
  unfold eC; rw [← Complex.exp_add]; push_cast; ring_nf

theorem norm_eC_sub_le (s t : ℝ) : ‖eC s - eC t‖ ≤ 2 * π * |s - t| := by
  have e : eC s - eC t = eC t * (Complex.exp (Complex.I * ((2 * π * (s - t) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, show s = t + (s - t) by ring, eC_add]
    unfold eC; push_cast; ring_nf
  rw [e, norm_mul, norm_eC, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

/-- `Φ(u) = ψ̂₀(c₁u) e(c₂u)`: bounded by `B` and `(ℓ|c₁| + 2πB|c₂|)`-Lipschitz. -/
theorem phi_bounds {B ℓ : ℝ} (hB : ∀ ξ, ‖psiHat ξ‖ ≤ B)
    (hℓ : ∀ ξ η, ‖psiHat ξ - psiHat η‖ ≤ ℓ * |ξ - η|) (c₁ c₂ : ℝ) :
    (∀ u, ‖psiHat (c₁ * u) * eC (c₂ * u)‖ ≤ B) ∧
    ∀ u v, ‖psiHat (c₁ * u) * eC (c₂ * u) - psiHat (c₁ * v) * eC (c₂ * v)‖ ≤
      (ℓ * |c₁| + 2 * π * B * |c₂|) * |u - v| := by
  refine ⟨fun u => by rw [norm_mul, norm_eC, mul_one]; exact hB _, fun u v => ?_⟩
  have e : psiHat (c₁ * u) * eC (c₂ * u) - psiHat (c₁ * v) * eC (c₂ * v) =
      (psiHat (c₁ * u) - psiHat (c₁ * v)) * eC (c₂ * u) +
        psiHat (c₁ * v) * (eC (c₂ * u) - eC (c₂ * v)) := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_eC, mul_one]
  have h1 := hℓ (c₁ * u) (c₁ * v)
  have h2 := norm_eC_sub_le (c₂ * u) (c₂ * v)
  rw [← mul_sub, abs_mul] at h1 h2
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have := mul_le_mul (hB (c₁ * v)) h2 (norm_nonneg _) hB0
  nlinarith

-- PLACEHOLDER_C
end

end Goldbach1745928.V7.Lichtman
