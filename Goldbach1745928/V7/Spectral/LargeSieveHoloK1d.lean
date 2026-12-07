import Goldbach1745928.V7.Spectral.LargeSieveHoloK1c
import Goldbach1745928.V7.Spectral.LargeSieveL7Cor

/-!
# Holomorphic strong large sieve, K1d: one small modulus (owner: yuju)

`Bk = ∑∑ α_m β_n S(m,n;c) holoKer(4π√m√n/c) = −(2/π)∫_0^{π/2} g(v) T(cos v) dv` with
`T θ = trigForm c θ … sin`; `kernel_split` at `v₀ = √(c/N)` with `p3_trig_small` gives
`‖Bk‖ ≤ CK √(N/c) ‖α‖‖β‖ √p3Q` for `c ≤ N`.
-/

noncomputable section

open Real MeasureTheory Set Finset intervalIntegral

namespace Goldbach1745928.V7.Spectral.HK1

open L7 P3

/-- One modulus of the weighted holomorphic kernel. -/
def Bk (n : ℕ) (K : ℝ) (c : ℕ) (M : Finset ℤ) (α β : ℤ → ℂ) : ℂ :=
  ∑ m ∈ M, ∑ n' ∈ M, α m * β n' * kloosterman m n' c * holoKer (holoS n) (holoWt K) (xmn c m n')

lemma Bk_eq (n : ℕ) (K : ℝ) (c : ℕ) (M : Finset ℤ) (α β : ℤ → ℂ) :
    Bk n K c M α β = -((2 / π : ℝ) : ℂ) * ∫ v in (0 : ℝ)..(π / 2),
      ((holoG (holoS n) (holoWt K) v : ℝ) : ℂ) * trigForm c (Real.cos v) M M α β Real.sin := by
  unfold Bk trigForm
  simp_rw [holoKer_real (holoS n) (holoS_spec n) (holoWt K)]
  have hii : ∀ m n' : ℤ, IntervalIntegrable (fun v => ((holoG (holoS n) (holoWt K) v : ℝ) : ℂ) *
      (α m * β n' * kloosterman m n' c *
        (Real.sin (4 * π * Real.cos v * Real.sqrt m * Real.sqrt n' / c) : ℂ))) volume 0 (π / 2) :=
    fun m n' => by
      refine Continuous.intervalIntegrable ?_ _ _
      exact (Complex.continuous_ofReal.comp (holoG_cont _ _)).mul (continuous_const.mul
        (Complex.continuous_ofReal.comp (Real.continuous_sin.comp (by fun_prop))))
  have hfun : (fun v => ((holoG (holoS n) (holoWt K) v : ℝ) : ℂ) * ∑ m ∈ M, ∑ n' ∈ M,
      α m * β n' * kloosterman m n' c *
        (Real.sin (4 * π * Real.cos v * Real.sqrt m * Real.sqrt n' / c) : ℂ)) =
      fun v => ∑ m ∈ M, ∑ n' ∈ M, ((holoG (holoS n) (holoWt K) v : ℝ) : ℂ) *
        (α m * β n' * kloosterman m n' c *
          (Real.sin (4 * π * Real.cos v * Real.sqrt m * Real.sqrt n' / c) : ℂ)) := by
    ext v; simp only [Finset.mul_sum]
  have hii2 : ∀ m : ℤ, IntervalIntegrable (fun v => ∑ n' ∈ M,
      ((holoG (holoS n) (holoWt K) v : ℝ) : ℂ) * (α m * β n' * kloosterman m n' c *
        (Real.sin (4 * π * Real.cos v * Real.sqrt m * Real.sqrt n' / c) : ℂ))) volume 0 (π / 2) :=
    fun m => by simpa only [Finset.sum_fn] using IntervalIntegrable.sum M fun n' _ => hii m n'
  rw [hfun, intervalIntegral.integral_finsetSum fun m _ => hii2 m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_finsetSum fun n' _ => hii m n', Finset.mul_sum]
  refine Finset.sum_congr rfl fun n' _ => ?_
  rw [intervalIntegral.integral_ofReal]
  have e : ∀ v : ℝ, ((holoG (holoS n) (holoWt K) v : ℝ) : ℂ) * (α m * β n' * kloosterman m n' c *
      (Real.sin (4 * π * Real.cos v * Real.sqrt m * Real.sqrt n' / c) : ℂ)) =
      (α m * β n' * kloosterman m n' c) *
        ((Real.sin (xmn c m n' * Real.cos v) * holoG (holoS n) (holoWt K) v : ℝ) : ℂ) := by
    intro v
    rw [show 4 * π * Real.cos v * Real.sqrt m * Real.sqrt n' / c = xmn c m n' * Real.cos v by
      unfold xmn; ring]
    push_cast; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal]
  push_cast; ring

lemma trigForm_zero (c : ℕ) (M : Finset ℤ) (α β : ℤ → ℂ) : trigForm c 0 M M α β Real.sin = 0 := by
  unfold trigForm; simp

/-- The `K`-free constant of K1d. -/
def CK : ℝ := 2 / π * ((Real.sqrt 3 * Real.exp 1 ^ 2 * (π / 2) +
    2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 * Real.sqrt 6) + 2 * Real.exp 1 ^ 3 * (8 * π * Real.sqrt 6) +
    2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 * Real.sqrt (3 * π / 2) * 2)

lemma CK_nonneg : 0 ≤ CK := by unfold CK; have := Real.pi_pos; positivity

/-- **K1d**: one modulus `c ≤ N`. -/
theorem Bk_bound (A : ℕ) : ∃ Kp : ℝ, 0 < Kp ∧ ∀ {N : ℝ}, 20 * ((A : ℝ) + 2) ≤ N → 80 ≤ N →
    ∀ {c : ℕ}, 0 < c → (c : ℝ) ≤ N → ∀ {M : Finset ℤ}, (∀ m ∈ M, N ≤ m ∧ (m : ℝ) ≤ 2 * N) →
    ∀ {K : ℝ}, 1 ≤ K → ∀ n : ℕ, (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1 → ∀ α β : ℤ → ℂ,
    ‖Bk n K c M α β‖ ≤ CK * Real.sqrt (N / c) *
      (Lnorm M α * Lnorm M β * Real.sqrt (p3Q Kp N A c M.card)) := by
  obtain ⟨Kp, hKp, h⟩ := p3_trig_small A
  refine ⟨Kp, hKp, ?_⟩
  intro N hNA hN c hc hcN M hM K hK n hn α β
  have hN0 : 0 < N := by linarith
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hpi := Real.pi_pos
  have hQ := p3Q_nonneg hKp hN0 A c M.card
  set Q := Real.sqrt (p3Q Kp N A c M.card) with hQdef
  have hQ0 : 0 ≤ Q := Real.sqrt_nonneg _
  have hP : ∀ θ : ℝ, 0 < θ → θ ≤ 1 → ∀ f ∈ ({Real.cos, Real.sin} : Set (ℝ → ℝ)), ∀ α' β' : ℤ → ℂ,
      ‖trigForm c θ M M α' β' f‖ ≤ Real.sqrt (3 / θ) * Lnorm M α' * Lnorm M β' * Q := by
    intro θ hθ hθ1 f hf α' β'
    have h2 := h hNA hN c hc hθ hθ1 hM hM α' β' f hf
    have e : 3 / θ * ((∑ n ∈ M, ‖β' n‖ ^ 2) * (∑ m ∈ M, ‖α' m‖ ^ 2) * p3Q Kp N A c M.card) =
        (Real.sqrt (3 / θ) * Lnorm M α' * Lnorm M β' * Q) ^ 2 := by
      unfold Lnorm
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hQdef, Real.sq_sqrt hQ,
        Real.sq_sqrt (sum_nonneg fun _ _ => by positivity),
        Real.sq_sqrt (sum_nonneg fun _ _ => by positivity)]
      ring
    rw [e] at h2
    have hnn : 0 ≤ Real.sqrt (3 / θ) * Lnorm M α' * Lnorm M β' * Q := by
      have := Lnorm_nonneg M α'; have := Lnorm_nonneg M β'; positivity
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hnn (by norm_num)).1 h2
  set L := Lnorm M α * Lnorm M β * Q with hL
  have hL0 : 0 ≤ L := by have := Lnorm_nonneg M α; have := Lnorm_nonneg M β; positivity
  set D := 4 * π / c * (Real.sqrt 6 * (2 * N)) * L with hD
  have hD0 : 0 ≤ D := by positivity
  set T : ℝ → ℂ := fun θ => trigForm c θ M M α β Real.sin with hTdef
  set T' : ℝ → ℂ := fun θ => ((4 * π / c : ℝ) : ℂ) * trigForm c θ M M (wSq α) (wSq β) Real.cos
  have hd : ∀ θ, HasDerivAt T (T' θ) θ := fun θ => hasDerivAt_trigForm_sin c M α β θ
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun θ => (hd θ).continuousAt
  have hT : ∀ θ, 0 < θ → θ ≤ 1 → ‖T θ‖ ≤ Real.sqrt (3 / θ) * L := by
    intro θ h0 h1
    have := hP θ h0 h1 Real.sin (by simp) α β
    simp only [hTdef, hL]; linarith [this]
  have hT' : ∀ θ, 1 / 2 ≤ θ → θ ≤ 1 → ‖T' θ‖ ≤ D := by
    intro θ h0 h1
    have h2 := hP θ (by linarith) h1 Real.cos (by simp) (wSq α) (wSq β)
    have a1 := Lnorm_wSq (fun m hm => ⟨hN0.le.trans (hM m hm).1, (hM m hm).2⟩) α
    have a2 := Lnorm_wSq (fun m hm => ⟨hN0.le.trans (hM m hm).1, (hM m hm).2⟩) β
    have h3 : Real.sqrt (3 / θ) ≤ Real.sqrt 6 := Real.sqrt_le_sqrt (by
      rw [div_le_iff₀ (by linarith)]; linarith)
    have h2N : Real.sqrt (2 * N) * Real.sqrt (2 * N) = 2 * N := Real.mul_self_sqrt (by linarith)
    simp only [T']
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hD, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h2.trans ?_) (by positivity)
    have := Lnorm_nonneg M α; have := Lnorm_nonneg M β
    have := Lnorm_nonneg M (wSq α); have := Lnorm_nonneg M (wSq β)
    calc Real.sqrt (3 / θ) * Lnorm M (wSq α) * Lnorm M (wSq β) * Q
        ≤ Real.sqrt 6 * (Real.sqrt (2 * N) * Lnorm M α) * (Real.sqrt (2 * N) * Lnorm M β) * Q := by
          gcongr
      _ = Real.sqrt 6 * (Real.sqrt (2 * N) * Real.sqrt (2 * N)) * L := by rw [hL]; ring
      _ = _ := by rw [h2N]
  set r := Real.sqrt (N / c) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = N / c := Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := by
    rw [hr]; exact Real.one_le_sqrt.2 (by rw [le_div_iff₀ hcR]; linarith)
  have hu₀ : 0 < 1 / r := by positivity
  have hu₁ : 1 / r ≤ 1 := by rw [div_le_one hr0]; exact hr1
  have hks := kernel_split hK n hn T T' hTc hd hL0 hD0 hT hT' hu₀ hu₁ (trigForm_zero c M α β)
  rw [Bk_eq, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hDr : D * (1 / r) = 8 * π * Real.sqrt 6 * r * L := by
    have hc' : (c : ℝ) = N / r ^ 2 := by rw [hr2]; field_simp
    rw [hD, hc']; field_simp; ring
  have hLr : L / (1 / r) = r * L := by field_simp
  set E := 2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 * Real.sqrt (3 * π / 2) * 2 with hE
  have hE0 : 0 ≤ E := by positivity
  calc 2 / π * ‖∫ v in (0 : ℝ)..(π / 2), ((holoG (holoS n) (holoWt K) v : ℝ) : ℂ) *
        trigForm c (Real.cos v) M M α β Real.sin‖
      ≤ 2 / π * ((Real.sqrt 3 * Real.exp 1 ^ 2 * (π / 2) + 2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 *
          Real.sqrt 6) * L / (1 / r) + 2 * Real.exp 1 ^ 3 * D * (1 / r) + E * L) := by
        gcongr
        have := hks; simp only [hTdef] at this; rw [hE]; linarith
    _ ≤ 2 / π * ((Real.sqrt 3 * Real.exp 1 ^ 2 * (π / 2) + 2 * Real.exp 1 ^ 3 * (π / 2) ^ 2 *
          Real.sqrt 6) * (r * L) + 2 * Real.exp 1 ^ 3 * (8 * π * Real.sqrt 6 * r * L) +
          E * (r * L)) := by
        rw [mul_div_assoc, hLr, mul_assoc (2 * Real.exp 1 ^ 3) D, hDr]
        gcongr
        nlinarith
    _ = _ := by rw [hE]; unfold CK; ring

end Goldbach1745928.V7.Spectral.HK1
