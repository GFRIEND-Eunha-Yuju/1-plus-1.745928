import Goldbach1745928.V7.Spectral.LargeSieveHoloK2b
import Goldbach1745928.V7.Spectral.LargeSieveHoloK1f

/-!
# Holomorphic strong large sieve, K2c: medium moduli `N^{1-δ} < γ ≤ 64πN` (owner: yuju)

`hBlk(holoKer) = −(2/π) ∫_0^{π/2} g(v) T(cos v) dv`, `T θ = hBlk(sin(xθ))`,
`T' θ = hBlk(x cos(xθ))`; `∫ g T(cos) = T(1)∫g + ∫ g (T(cos) − T(1))` with `|∫_0^{π/2} g| ≤ e²`,
`|g|(1 − cos v) ≤ 2e³`; `T(1)` by `expBlock_le`, `T'` by `expXBlock_le`.
-/

noncomputable section

open Real MeasureTheory Set Finset intervalIntegral ComplexConjugate

namespace Goldbach1745928.V7.Spectral

namespace HK2

variable {q : ℕ} {σ : SL2R} {N : ℝ} {a : ℕ → ℂ} {F : Finset (modulusSet q σ σ)}

lemma hBlk_integral (φ : ℝ → ℝ → ℂ) (hφ : ∀ x, Continuous (φ x)) (lo hi : ℝ) :
    hBlk q σ N a F (fun x => ∫ v in lo..hi, φ x v) =
      ∫ v in lo..hi, hBlk q σ N a F (fun x => φ x v) := by
  unfold hBlk
  have h3 : ∀ (γ : modulusSet q σ σ) (m n : ℕ), IntervalIntegrable (fun v =>
      conj (a m) * a n * ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
        φ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) v)) volume lo hi := fun γ m n =>
    (continuous_const.mul (continuous_const.mul (hφ _))).intervalIntegrable _ _
  have h2 : ∀ (γ : modulusSet q σ σ) (m : ℕ), IntervalIntegrable (fun v => ∑ n ∈ dyadic N,
      conj (a m) * a n * ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
        φ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) v)) volume lo hi := fun γ m => by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (dyadic N) fun n _ => h3 γ m n
  have h1 : ∀ (γ : modulusSet q σ σ), IntervalIntegrable (fun v => ∑ m ∈ dyadic N,
      ∑ n ∈ dyadic N,
      conj (a m) * a n * ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
        φ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) v)) volume lo hi := fun γ => by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum (dyadic N) fun m _ => h2 γ m
  rw [intervalIntegral.integral_finsetSum fun γ _ => h1 γ]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [intervalIntegral.integral_finsetSum fun m _ => h2 γ m]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_finsetSum fun n _ => h3 γ m n]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

lemma hasDerivAt_T (θ : ℝ) :
    HasDerivAt (fun θ => hBlk q σ N a F (fun x => ((Real.sin (x * θ) : ℝ) : ℂ)))
      (hBlk q σ N a F (fun x => ((x * Real.cos (x * θ) : ℝ) : ℂ))) θ := by
  unfold hBlk
  refine HasDerivAt.fun_sum fun γ _ => HasDerivAt.fun_sum fun m _ => HasDerivAt.fun_sum fun n _ => ?_
  set x := 4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ
  have h1 : HasDerivAt (fun θ : ℝ => x * θ) x θ := by simpa using (hasDerivAt_id θ).const_mul x
  have h2 := ((h1.sin).ofReal_comp).const_mul (conj (a m) * a n *
    ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ))
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun θ => ?_)
  · push_cast; ring
  · simp only; ring

/-- The exponential kernel as a function of `x`. -/
def E (s θ : ℝ) (x : ℝ) : ℂ := Complex.exp (Complex.I * ((s * (x * θ) : ℝ) : ℂ))

lemma hBlk_E (s θ : ℝ) : hBlk q σ N a F (E s θ) = ∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
    conj (a m) * a n * ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
      expW s θ m n γ) := by
  unfold hBlk E expW; simp only [Int.cast_natCast]

lemma hBlk_xE (s θ : ℝ) : hBlk q σ N a F (fun x => ((x : ℝ) : ℂ) * E s θ x) =
    ∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
    conj (a m) * a n * ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
      (((4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) : ℝ) : ℂ) * expW s θ m n γ) := by
  unfold hBlk E expW; simp only [Int.cast_natCast]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

lemma sin_E (θ x : ℝ) : ((Real.sin (x * θ) : ℝ) : ℂ) =
    (1 / (2 * Complex.I)) * E 1 θ x + (-(1 / (2 * Complex.I))) * E (-1) θ x := by
  unfold E
  rw [Complex.ofReal_sin, Complex.sin]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]; ring

lemma xcos_E (θ x : ℝ) : ((x * Real.cos (x * θ) : ℝ) : ℂ) =
    (1 / 2 : ℂ) * (((x : ℝ) : ℂ) * E 1 θ x) + (1 / 2 : ℂ) * (((x : ℝ) : ℂ) * E (-1) θ x) := by
  unfold E
  push_cast
  rw [Complex.cos]
  ring_nf

lemma norm_comb_le (u v : ℂ) (c : ℂ) (hc : ‖c‖ = 1 / 2) (d : ℂ) (hd : ‖d‖ = 1 / 2) (B : ℝ)
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) : ‖c * u + d * v‖ ≤ B := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hc, hd]; linarith

/-- **K2**: the medium moduli `N^{1-δ} < γ ≤ 64πN`. -/
theorem holoKer_medium (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 ≤ N → ∀ a : ℕ → ℂ,
      ∀ F : Finset (modulusSet q σ σ),
        (∀ γ ∈ F, N ^ (1 - δ) < (γ : ℝ) ∧ (γ : ℝ) ≤ 64 * Real.pi * N) →
      ∀ K : ℝ, 1 ≤ K → ∀ n : ℕ, (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1 →
        ‖hBlk q σ N a F (holoKer (holoS n) (holoWt K))‖ ≤ C * μ * N ^ (1 + 2 * δ) * l2sq N a := by
  obtain ⟨C1, hC1, H1⟩ := expBlock_le δ hδ hδ1
  obtain ⟨CX, hCX, HX⟩ := expXBlock_le δ hδ hδ1
  refine ⟨2 / Real.pi * (Real.exp 1 ^ 2 * C1 + Real.pi * Real.exp 1 ^ 3 * CX), by
    have := Real.pi_pos; positivity, fun q σ μ hc N hN a F hF K hK n hn => ?_⟩
  have hpi := Real.pi_pos
  have hμ0 : 0 ≤ μ := by rw [lichtmanCusp_mu hc]; positivity
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  have hN0 : 0 < N := by linarith
  have hNh : 1 / 2 ≤ N := by linarith
  set B1 := C1 * μ * N ^ (1 + δ) * l2sq N a with hB1
  set BX := CX * μ * N ^ (1 + 2 * δ) * l2sq N a with hBX
  have hBX0 : 0 ≤ BX := by positivity
  have hF64 : ∀ γ ∈ F, (γ : ℝ) ≤ 64 * Real.pi * N := fun γ hγ => (hF γ hγ).2
  set T : ℝ → ℂ := fun θ => hBlk q σ N a F (fun x => ((Real.sin (x * θ) : ℝ) : ℂ)) with hTdef
  set T' : ℝ → ℂ := fun θ => hBlk q σ N a F (fun x => ((x * Real.cos (x * θ) : ℝ) : ℂ))
  have hd : ∀ θ, HasDerivAt T (T' θ) θ := fun θ => hasDerivAt_T θ
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun θ => (hd θ).continuousAt
  have hT1 : ‖T 1‖ ≤ B1 := by
    simp only [hTdef]
    simp_rw [sin_E 1]
    rw [hBlk_add, hBlk_smul, hBlk_smul, hBlk_E, hBlk_E]
    refine norm_comb_le _ _ _ (by simp) _ (by simp) _ ?_ ?_
    · exact H1 q σ μ hc N hNh 1 zero_le_one le_rfl 1 (by simp) a F hF64
    · exact H1 q σ μ hc N hNh 1 zero_le_one le_rfl (-1) (by simp) a F hF64
  have hT' : ∀ θ, 0 ≤ θ → θ ≤ 1 → ‖T' θ‖ ≤ BX := by
    intro θ h0 h1
    simp only [T']
    simp_rw [xcos_E θ]
    rw [hBlk_add, hBlk_smul, hBlk_smul, hBlk_xE, hBlk_xE]
    refine norm_comb_le _ _ _ (by simp) _ (by simp) _ ?_ ?_
    · exact HX q σ μ hc N hNh θ h0 h1 1 (by simp) a F hF
    · exact HX q σ μ hc N hNh θ h0 h1 (-1) (by simp) a F hF
  set g := holoG (holoS n) (holoWt K) with hg
  have hrep : hBlk q σ N a F (holoKer (holoS n) (holoWt K)) =
      -(2 / Real.pi : ℂ) * ∫ v in (0 : ℝ)..(Real.pi / 2), ((g v : ℝ) : ℂ) * T (Real.cos v) := by
    have e1 : holoKer (holoS n) (holoWt K) = fun x => -(2 / Real.pi : ℂ) *
        ∫ v in (0 : ℝ)..(Real.pi / 2), ((Real.sin (x * Real.cos v) * g v : ℝ) : ℂ) :=
      funext fun x => holoKer_real (holoS n) (holoS_spec n) (holoWt K) x
    rw [e1, hBlk_smul, hBlk_integral (fun x v => ((Real.sin (x * Real.cos v) * g v : ℝ) : ℂ))
      (fun x => Complex.continuous_ofReal.comp ((Real.continuous_sin.comp
        (continuous_const.mul Real.continuous_cos)).mul (holoG_cont _ _)))]
    congr 1
    refine intervalIntegral.integral_congr fun v _ => ?_
    simp only [hTdef]
    rw [← hBlk_smul]
    congr 1
    funext x
    push_cast; ring
  rw [hrep, norm_mul, norm_neg, show (2 / Real.pi : ℂ) = ((2 / Real.pi : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  -- split
  have hc1 : Continuous fun v => ((g v : ℝ) : ℂ) * T 1 :=
    (Complex.continuous_ofReal.comp (holoG_cont _ _)).mul continuous_const
  have hc2 : Continuous fun v => ((g v : ℝ) : ℂ) * (T (Real.cos v) - T 1) :=
    (Complex.continuous_ofReal.comp (holoG_cont _ _)).mul
      ((hTc.comp Real.continuous_cos).sub continuous_const)
  have e3 : ∫ v in (0 : ℝ)..(Real.pi / 2), ((g v : ℝ) : ℂ) * T (Real.cos v) =
      T 1 * ((∫ v in (0 : ℝ)..(Real.pi / 2), g v : ℝ) : ℂ) +
        ∫ v in (0 : ℝ)..(Real.pi / 2), ((g v : ℝ) : ℂ) * (T (Real.cos v) - T 1) := by
    have e4 : T 1 * ((∫ v in (0 : ℝ)..(Real.pi / 2), g v : ℝ) : ℂ) =
        ∫ v in (0 : ℝ)..(Real.pi / 2), ((g v : ℝ) : ℂ) * T 1 := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]; ring
    rw [e4, ← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun v _ => ?_
    ring
  rw [e3]
  have ha : ‖T 1 * ((∫ v in (0 : ℝ)..(Real.pi / 2), g v : ℝ) : ℂ)‖ ≤ B1 * Real.exp 1 ^ 2 := by
    have h2 := HK1.int_g_le hK n (b := Real.pi / 2) (by positivity) le_rfl
    rw [show Real.exp 1 ^ 2 * (Real.pi / 2) / (Real.pi / 2) = Real.exp 1 ^ 2 by field_simp] at h2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hT1 h2 (abs_nonneg _) ((norm_nonneg _).trans hT1)
  have hb : ‖∫ v in (0 : ℝ)..(Real.pi / 2), ((g v : ℝ) : ℂ) * (T (Real.cos v) - T 1)‖ ≤
      2 * Real.exp 1 ^ 3 * BX * (Real.pi / 2) := by
    have hpt : ∀ v ∈ Set.uIoc (0 : ℝ) (Real.pi / 2), ‖((g v : ℝ) : ℂ) * (T (Real.cos v) - T 1)‖ ≤
        2 * Real.exp 1 ^ 3 * BX := by
      intro v hv
      rw [Set.uIoc_of_le (by positivity)] at hv
      have hc0 : 0 ≤ Real.cos v := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hv.1], hv.2⟩
      have hc1 := Real.cos_le_one v
      have mvt := norm_image_sub_le_of_norm_deriv_le_segment' (f := T) (a := Real.cos v) (b := 1)
        (fun x _ => (hd x).hasDerivWithinAt)
        (fun x hx => hT' x (hc0.trans hx.1) hx.2.le) 1 ⟨hc1, le_rfl⟩
      have hs := HK1.one_sub_cos_le_sin_sq hv.1.le hv.2
      have hgs := HK1.g_sin_sq_le hK n hn v
      have hga := abs_nonneg (g v)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← norm_neg, neg_sub]
      calc |g v| * ‖T 1 - T (Real.cos v)‖ ≤ |g v| * (BX * (1 - Real.cos v)) := by gcongr
        _ ≤ |g v| * (BX * Real.sin v ^ 2) := by gcongr
        _ = BX * (|g v| * Real.sin v ^ 2) := by ring
        _ ≤ BX * (2 * Real.exp 1 ^ 3) := by gcongr
        _ = _ := by ring
    refine (norm_integral_le_of_norm_le_const hpt).trans (le_of_eq ?_)
    rw [sub_zero, abs_of_pos (by positivity)]
  have hNle : N ^ (1 + δ) ≤ N ^ (1 + 2 * δ) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hB1' : B1 ≤ C1 * μ * N ^ (1 + 2 * δ) * l2sq N a := by
    rw [hB1]; gcongr
  calc 2 / Real.pi * ‖T 1 * ((∫ v in (0 : ℝ)..(Real.pi / 2), g v : ℝ) : ℂ) +
        ∫ v in (0 : ℝ)..(Real.pi / 2), ((g v : ℝ) : ℂ) * (T (Real.cos v) - T 1)‖
      ≤ 2 / Real.pi * (B1 * Real.exp 1 ^ 2 + 2 * Real.exp 1 ^ 3 * BX * (Real.pi / 2)) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add ha hb)
    _ ≤ 2 / Real.pi * (C1 * μ * N ^ (1 + 2 * δ) * l2sq N a * Real.exp 1 ^ 2 +
          2 * Real.exp 1 ^ 3 * BX * (Real.pi / 2)) := by gcongr
    _ = _ := by rw [hBX]; ring

end HK2

end Goldbach1745928.V7.Spectral
