import Goldbach1745928.V7.Spectral.LargeSieveL7Form
import Goldbach1745928.V7.Spectral.LargeSieveL7RInt

/-!
# L7e: per-modulus bound for `Bh` from a P3-type bound on `trigForm` (spec1)

Hypothesis (from `p3_trig`): `‖trigForm c θ M M α β f‖ ≤ √(3θ) ‖α‖ ‖β‖ Q` for `θ ≥ 1`,
`f ∈ {cos, sin}`.  Conclusion, for `M ⊆ [N, 2N]`, `0 < u₀ ≤ 1`:
`‖Bh‖ ≤ (8√6 π hC u₀ N / c + √3 hC / u₀ + (√6 hC + 2 CR) c / (4π N u₀³)) ‖α‖ ‖β‖ Q`.
-/

open Real MeasureTheory Set Filter Finset

namespace Goldbach1745928.V7.Spectral.L7

open L6 P3

/-- `‖α‖₂` on `M`. -/
noncomputable def Lnorm (M : Finset ℤ) (α : ℤ → ℂ) : ℝ := Real.sqrt (∑ m ∈ M, ‖α m‖ ^ 2)

lemma Lnorm_nonneg (M : Finset ℤ) (α : ℤ → ℂ) : 0 ≤ Lnorm M α := Real.sqrt_nonneg _

lemma Lnorm_wSq {M : Finset ℤ} {N : ℝ} (hM : ∀ m ∈ M, 0 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * N)
    (α : ℤ → ℂ) : Lnorm M (wSq α) ≤ Real.sqrt (2 * N) * Lnorm M α := by
  unfold Lnorm
  rw [← Real.sqrt_mul' _ (Finset.sum_nonneg fun _ _ => by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm => ?_
  unfold wSq
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (hM m hm).1, mul_comm]
  gcongr; exact (hM m hm).2

lemma Lnorm_wInv {M : Finset ℤ} {N : ℝ} (hN : 0 < N) (hM : ∀ m ∈ M, N ≤ (m : ℝ))
    (α : ℤ → ℂ) : Lnorm M (wInv α) ≤ Lnorm M α / Real.sqrt N := by
  unfold Lnorm
  rw [← Real.sqrt_div' _ hN.le]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun m hm => ?_
  have hm0 : 0 < (m : ℝ) := hN.trans_le (hM m hm)
  unfold wInv
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hm0.le]
  gcongr; exact hM m hm

lemma hasDerivAt_trigForm_cos (c : ℕ) (M : Finset ℤ) (α β : ℤ → ℂ) (θ : ℝ) :
    HasDerivAt (fun θ => trigForm c θ M M α β Real.cos)
      (-((4 * π / c : ℝ) : ℂ) * trigForm c θ M M (wSq α) (wSq β) Real.sin) θ := by
  unfold trigForm
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun m hm => ?_
  rw [Finset.mul_sum]
  refine HasDerivAt.fun_sum fun n hn => ?_
  have h1 : HasDerivAt (fun θ : ℝ => 4 * π * θ * Real.sqrt m * Real.sqrt n / c)
      (4 * π * Real.sqrt m * Real.sqrt n / c) θ := by
    have := ((((hasDerivAt_id θ).const_mul (4 * π)).mul_const (Real.sqrt m)).mul_const
      (Real.sqrt n)).div_const (c : ℝ)
    simpa using this
  have h2 := (h1.cos.ofReal_comp).const_mul (α m * β n * kloosterman m n c)
  refine h2.congr_deriv ?_
  unfold wSq
  push_cast; ring

lemma cosh_sub_one_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : Real.cosh u - 1 ≤ u ^ 2 := by
  have h := Real.cosh_le_exp_half_sq u
  rcases hu0.eq_or_lt with rfl | hpos
  · simp
  have y0 : 0 < u ^ 2 / 2 := by positivity
  have y1 : u ^ 2 / 2 ≤ 1 / 2 := by nlinarith
  have e := Real.exp_bound_div_one_sub_of_interval' y0 (by linarith)
  have : 1 / (1 - u ^ 2 / 2) ≤ 1 + u ^ 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

lemma sqrt_cosh_le_exp {u : ℝ} (hu : 0 ≤ u) : Real.sqrt (Real.cosh u) ≤ Real.exp (u / 2) := by
  rw [Real.exp_half]
  refine Real.sqrt_le_sqrt ?_
  rw [Real.cosh_eq]
  have := Real.exp_le_exp.2 (by linarith : -u ≤ u)
  linarith

lemma norm_sub3_le (a b c d : ℂ) : ‖a - b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
  have := norm_sub_le (a - b - c) d
  have := norm_sub_le (a - b) c
  have := norm_sub_le a b
  linarith

/-- The P3-type hypothesis on one modulus. -/
def P3Hyp (c : ℕ) (M : Finset ℤ) (Q : ℝ) : Prop :=
  ∀ θ : ℝ, 1 ≤ θ → ∀ f ∈ ({Real.cos, Real.sin} : Set (ℝ → ℝ)), ∀ α β : ℤ → ℂ,
    ‖trigForm c θ M M α β f‖ ≤ Real.sqrt (3 * θ) * Lnorm M α * Lnorm M β * Q

section bounds
variable {K : ℝ} (hK : 1 ≤ K) {c : ℕ} (hc : 0 < c) {N : ℝ} (hN : 0 < N) {M : Finset ℤ}
  (hM : ∀ m ∈ M, N ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * N) {Q : ℝ} (hQ : 0 ≤ Q) (hP : P3Hyp c M Q)
  (α β : ℤ → ℂ) {u₀ : ℝ} (hu₀ : 0 < u₀) (hu₁ : u₀ ≤ 1)
include hK hc hN hM hQ hP hu₀ hu₁

omit hK hc hu₀ hu₁ in
lemma fs_le {θ : ℝ} (hθ : 1 ≤ θ) :
    ‖trigForm c θ M M (wInv α) (wInv β) Real.sin‖ ≤
      Real.sqrt (3 * θ) * (Lnorm M α * Lnorm M β * Q) / N := by
  have h := hP θ hθ Real.sin (by simp) (wInv α) (wInv β)
  have a1 := Lnorm_wInv hN (fun m hm => (hM m hm).1) α
  have a2 := Lnorm_wInv hN (fun m hm => (hM m hm).1) β
  have hsN : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
  have hs0 := Real.sqrt_pos.2 hN
  refine h.trans ?_
  have : Lnorm M (wInv α) * Lnorm M (wInv β) ≤ (Lnorm M α / Real.sqrt N) * (Lnorm M β / Real.sqrt N) :=
    mul_le_mul a1 a2 (Lnorm_nonneg _ _) (div_nonneg (Lnorm_nonneg _ _) hs0.le)
  calc Real.sqrt (3 * θ) * Lnorm M (wInv α) * Lnorm M (wInv β) * Q
      = Real.sqrt (3 * θ) * (Lnorm M (wInv α) * Lnorm M (wInv β)) * Q := by ring
    _ ≤ Real.sqrt (3 * θ) * ((Lnorm M α / Real.sqrt N) * (Lnorm M β / Real.sqrt N)) * Q := by
        gcongr
    _ = _ := by rw [div_mul_div_comm, hsN]; ring

lemma T1_le :
    ‖∫ u in Ioc 0 u₀, (ksHr K u : ℂ) *
        (trigForm c (Real.cosh u) M M α β Real.cos - trigForm c 1 M M α β Real.cos)‖ ≤
      hC * (4 * π / c) * (Real.sqrt 6 * (2 * N)) * (Lnorm M α * Lnorm M β * Q) * u₀ := by
  set L := Lnorm M α * Lnorm M β * Q
  have hL : 0 ≤ L := by have := Lnorm_nonneg M α; have := Lnorm_nonneg M β; positivity
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hB : ∀ s ∈ Ico 1 (Real.cosh u₀),
      ‖-((4 * π / c : ℝ) : ℂ) * trigForm c s M M (wSq α) (wSq β) Real.sin‖ ≤
        (4 * π / c) * (Real.sqrt 6 * (2 * N)) * L := by
    intro s hs
    have h := hP s hs.1 Real.sin (by simp) (wSq α) (wSq β)
    have a1 := Lnorm_wSq (fun m hm => ⟨hN.le.trans (hM m hm).1, (hM m hm).2⟩) α
    have a2 := Lnorm_wSq (fun m hm => ⟨hN.le.trans (hM m hm).1, (hM m hm).2⟩) β
    have hs2 : s ≤ 2 := by
      have : Real.cosh u₀ ≤ Real.cosh 1 := by
        rw [Real.cosh_le_cosh, abs_of_pos hu₀, abs_one]; exact hu₁
      linarith [hs.2, cosh_one_le_two]
    have h3 : Real.sqrt (3 * s) ≤ Real.sqrt 6 := Real.sqrt_le_sqrt (by linarith)
    have h2N : Real.sqrt (2 * N) * Real.sqrt (2 * N) = 2 * N := Real.mul_self_sqrt (by linarith)
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      mul_assoc]
    refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
    have : Lnorm M (wSq α) * Lnorm M (wSq β) ≤
        (Real.sqrt (2 * N) * Lnorm M α) * (Real.sqrt (2 * N) * Lnorm M β) :=
      mul_le_mul a1 a2 (Lnorm_nonneg _ _) (by have := Lnorm_nonneg M α; positivity)
    calc Real.sqrt (3 * s) * Lnorm M (wSq α) * Lnorm M (wSq β) * Q
        = Real.sqrt (3 * s) * (Lnorm M (wSq α) * Lnorm M (wSq β)) * Q := by ring
      _ ≤ Real.sqrt 6 * ((Real.sqrt (2 * N) * Lnorm M α) * (Real.sqrt (2 * N) * Lnorm M β)) * Q := by
          have := mul_nonneg (Lnorm_nonneg M (wSq α)) (Lnorm_nonneg M (wSq β))
          gcongr
      _ = Real.sqrt 6 * (Real.sqrt (2 * N) * Real.sqrt (2 * N)) * L := by simp only [L]; ring
      _ = Real.sqrt 6 * (2 * N) * L := by rw [h2N]
  have hpt : ∀ u ∈ Ioc 0 u₀, ‖(ksHr K u : ℂ) *
      (trigForm c (Real.cosh u) M M α β Real.cos - trigForm c 1 M M α β Real.cos)‖ ≤
        hC * (4 * π / c) * (Real.sqrt 6 * (2 * N)) * L := by
    intro u hu
    have u0 := hu.1
    have hcu : 1 ≤ Real.cosh u := Real.one_le_cosh u
    have hcu0 : Real.cosh u ≤ Real.cosh u₀ := by
      rw [Real.cosh_le_cosh, abs_of_pos u0, abs_of_pos hu₀]; exact hu.2
    have mvt := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun θ => trigForm c θ M M α β Real.cos)
      (fun x _ => (hasDerivAt_trigForm_cos c M α β x).hasDerivWithinAt)
      (fun x hx => hB x ⟨hx.1, hx.2.trans_le hcu0⟩) (Real.cosh u) ⟨hcu, le_rfl⟩
    have hH := abs_ksHr_le hK u0
    have hcs := cosh_sub_one_le u0.le (hu.2.trans hu₁)
    have hX : 0 ≤ (4 * π / c) * (Real.sqrt 6 * (2 * N)) * L := by positivity
    have hHn : 0 ≤ hC / u ^ 2 := (abs_nonneg _).trans hH
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |ksHr K u| * ‖trigForm c (Real.cosh u) M M α β Real.cos - trigForm c 1 M M α β Real.cos‖
        ≤ (hC / u ^ 2) * ((4 * π / c) * (Real.sqrt 6 * (2 * N)) * L * (Real.cosh u - 1)) := by
          gcongr
      _ ≤ (hC / u ^ 2) * ((4 * π / c) * (Real.sqrt 6 * (2 * N)) * L * u ^ 2) := by
          have : 0 ≤ hC / u ^ 2 := (abs_nonneg _).trans hH
          gcongr
      _ = hC * (4 * π / c) * (Real.sqrt 6 * (2 * N)) * L := by field_simp
  have hm : volume (Ioc (0 : ℝ) u₀) < ⊤ := by simp
  refine (norm_setIntegral_le_of_norm_le_const hm hpt).trans (le_of_eq ?_)
  rw [Real.volume_real_Ioc_of_le hu₀.le, sub_zero]

omit hc hN hM hQ hP hu₁ in
lemma int_Ioi_H_le : |∫ u in Ioi u₀, ksHr K u| ≤ hC / u₀ := by
  have i2 := integrableOn_inv_pow hu₀ (n := 2) (by norm_num)
  have h := norm_integral_le_of_norm_le (i2.const_mul hC)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : u ∈ Ioi u₀) => by
      rw [Real.norm_eq_abs]
      have := abs_ksHr_le hK (hu₀.trans hu)
      rwa [div_eq_mul_one_div] at this)
  rw [Real.norm_eq_abs] at h
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul,
    ← setIntegral_congr_fun measurableSet_Ioi (fun u hu => rpow_neg_nat (hu₀.trans hu) 2),
    integral_Ioi_rpow_of_lt (by norm_num) hu₀,
    show (-((2 : ℕ) : ℝ) + 1) = -(1 : ℕ) by norm_num, rpow_neg_nat hu₀]
  push_cast; field_simp

omit hc hN hM hQ hu₁ in
lemma T2_le : ‖((∫ u in Ioi u₀, ksHr K u : ℝ) : ℂ) * trigForm c 1 M M α β Real.cos‖ ≤
    hC / u₀ * (Real.sqrt 3 * (Lnorm M α * Lnorm M β * Q)) := by
  have h := hP 1 le_rfl Real.cos (by simp) α β
  rw [mul_one] at h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul (int_Ioi_H_le hK hu₀) (h.trans (le_of_eq (by ring))) (norm_nonneg _)
    (by have := hC_nonneg; positivity)

lemma T3_le : ‖((ksHr K u₀ / Real.sinh u₀ * (c / (4 * π)) : ℝ) : ℂ) *
      trigForm c (Real.cosh u₀) M M (wInv α) (wInv β) Real.sin‖ ≤
    hC / u₀ ^ 3 * (c / (4 * π)) * (Real.sqrt 6 * (Lnorm M α * Lnorm M β * Q) / N) := by
  have hcu0 : Real.cosh u₀ ≤ 2 := by
    have : Real.cosh u₀ ≤ Real.cosh 1 := by
      rw [Real.cosh_le_cosh, abs_of_pos hu₀, abs_one]; exact hu₁
    linarith [cosh_one_le_two]
  have hF := fs_le hN hM hQ hP α β (Real.one_le_cosh u₀)
  have h6 : Real.sqrt (3 * Real.cosh u₀) ≤ Real.sqrt 6 := Real.sqrt_le_sqrt (by linarith)
  have hL : 0 ≤ Lnorm M α * Lnorm M β * Q := by
    have := Lnorm_nonneg M α; have := Lnorm_nonneg M β; positivity
  have hF' : ‖trigForm c (Real.cosh u₀) M M (wInv α) (wInv β) Real.sin‖ ≤
      Real.sqrt 6 * (Lnorm M α * Lnorm M β * Q) / N :=
    hF.trans (by gcongr)
  have s0 : 0 < Real.sinh u₀ := Real.sinh_pos_iff.2 hu₀
  have su : u₀ ≤ Real.sinh u₀ := Real.self_le_sinh_iff.2 hu₀.le
  have hH := abs_ksHr_le hK hu₀
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hA : |ksHr K u₀ / Real.sinh u₀ * (c / (4 * π))| ≤ hC / u₀ ^ 3 * (c / (4 * π)) := by
    rw [abs_mul, abs_div, abs_of_pos s0, abs_of_pos (by positivity : (0 : ℝ) < c / (4 * π))]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ s0]
    calc |ksHr K u₀| ≤ hC / u₀ ^ 2 := hH
      _ = hC / u₀ ^ 3 * u₀ := by field_simp
      _ ≤ hC / u₀ ^ 3 * Real.sinh u₀ := by
          have := hC_nonneg; gcongr
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul hA hF' (norm_nonneg _) (by have := hC_nonneg; positivity)

lemma T4_le : ‖((c / (4 * π) : ℝ) : ℂ) *
      ∫ u in Ioi u₀, (ksR K u : ℂ) * trigForm c (Real.cosh u) M M (wInv α) (wInv β) Real.sin‖ ≤
    c / (4 * π) * (Real.sqrt 3 * (Lnorm M α * Lnorm M β * Q) / N) * (CR / u₀ ^ 3) := by
  set L := Lnorm M α * Lnorm M β * Q
  have hL : 0 ≤ L := by have := Lnorm_nonneg M α; have := Lnorm_nonneg M β; positivity
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have ig := (integrableOn_R_exp hK hu₀).const_mul (Real.sqrt 3 * L / N)
  have h := norm_integral_le_of_norm_le
    (f := fun u => (ksR K u : ℂ) * trigForm c (Real.cosh u) M M (wInv α) (wInv β) Real.sin) ig
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : u ∈ Ioi u₀) => by
      have up : 0 < u := hu₀.trans hu
      have hF := fs_le hN hM hQ hP α β (Real.one_le_cosh u)
      have e1 : Real.sqrt (3 * Real.cosh u) ≤ Real.sqrt 3 * Real.exp (u / 2) := by
        rw [Real.sqrt_mul (by norm_num)]
        gcongr; exact sqrt_cosh_le_exp up.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |ksR K u| * ‖trigForm c (Real.cosh u) M M (wInv α) (wInv β) Real.sin‖
          ≤ |ksR K u| * (Real.sqrt (3 * Real.cosh u) * L / N) := by gcongr
        _ ≤ |ksR K u| * (Real.sqrt 3 * Real.exp (u / 2) * L / N) := by gcongr
        _ = Real.sqrt 3 * L / N * (|ksR K u| * Real.exp (u / 2)) := by ring)
  rw [integral_const_mul] at h
  have hI := int_R_le hK hu₀ hu₁
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left hI (by positivity)

/-- **L7e**: per-modulus bound. -/
theorem Bh_bound : ‖Bh K c M α β‖ ≤
    (hC * (4 * π / c) * (Real.sqrt 6 * (2 * N)) * u₀ + hC / u₀ * Real.sqrt 3 +
      hC / u₀ ^ 3 * (c / (4 * π)) * (Real.sqrt 6 / N) +
      c / (4 * π) * (Real.sqrt 3 / N) * (CR / u₀ ^ 3)) * (Lnorm M α * Lnorm M β * Q) := by
  have hM0 : ∀ m ∈ M, 0 < (m : ℝ) := fun m hm => hN.trans_le (hM m hm).1
  rw [Bh_split hK hc hM0 α β hu₀]
  have t1 := T1_le hK hc hN hM hQ hP α β hu₀ hu₁
  have t2 := T2_le hK hP α β hu₀
  have t3 := T3_le hK hc hN hM hQ hP α β hu₀ hu₁
  have t4 := T4_le hK hc hN hM hQ hP α β hu₀ hu₁
  refine (norm_sub3_le _ _ _ _).trans ?_
  have e : (hC * (4 * π / c) * (Real.sqrt 6 * (2 * N)) * u₀ + hC / u₀ * Real.sqrt 3 +
      hC / u₀ ^ 3 * (c / (4 * π)) * (Real.sqrt 6 / N) +
      c / (4 * π) * (Real.sqrt 3 / N) * (CR / u₀ ^ 3)) * (Lnorm M α * Lnorm M β * Q) =
      hC * (4 * π / c) * (Real.sqrt 6 * (2 * N)) * (Lnorm M α * Lnorm M β * Q) * u₀ +
      hC / u₀ * (Real.sqrt 3 * (Lnorm M α * Lnorm M β * Q)) +
      hC / u₀ ^ 3 * (c / (4 * π)) * (Real.sqrt 6 * (Lnorm M α * Lnorm M β * Q) / N) +
      c / (4 * π) * (Real.sqrt 3 * (Lnorm M α * Lnorm M β * Q) / N) * (CR / u₀ ^ 3) := by ring
  rw [e]
  linarith

end bounds

end Goldbach1745928.V7.Spectral.L7
