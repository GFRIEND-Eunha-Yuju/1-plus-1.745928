import Goldbach1745928.V7.Transfer.LargeMobSWPsi
import Goldbach1745928.V7.Transfer.LargeMobSWScale

/-!
# The Möbius bootstrap: `M(x, χ) ≪ x / (log x)^{a/2}` for every `a`

`GoodExp a`: uniformly for nonprincipal `χ` mod `q ≤ (log x)^{C'}` (every `C'`),
`|∑_{n ≤ x} μ(n) χ(n)| ≤ c x / (√log x)^a`. Each step gains one factor `√log x`.
-/

open Finset

namespace Goldbach1745928.V7.Transfer.MobSW

/-- The bootstrap hypothesis at exponent `a/2`. -/
def GoodExp (a : ℕ) : Prop :=
  ∀ C' : ℕ, ∃ c x₀ : ℝ, 0 ≤ c ∧ ∀ x : ℕ, x₀ ≤ x → ∀ q : ℕ, 1 ≤ q →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → (q : ℝ) ≤ Real.log x ^ C' →
      ‖Mf (muChi χ) x‖ ≤ c * x / Real.sqrt (Real.log x) ^ a

theorem norm_Mf_muChi_le {q : ℕ} (χ : DirichletCharacter ℂ q) (t : ℕ) :
    ‖Mf (muChi χ) t‖ ≤ t := by
  unfold Mf
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun n _ => norm_muChi_le χ n).trans ?_
  simp

theorem goodExp_zero : GoodExp 0 := fun _ =>
  ⟨1, 0, zero_le_one, fun x _ _ _ χ _ _ => by simpa using norm_Mf_muChi_le χ x⟩

theorem pow_le_half_pow (y : ℝ) (m : ℕ) (hy : 2 ^ (m + 1) ≤ y) : y ^ m ≤ (y / 2) ^ (m + 1) := by
  have h2 : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  have hy0 : 0 ≤ y := le_trans h2.le hy
  rw [div_pow, le_div_iff₀ h2, pow_succ]
  exact mul_le_mul_of_nonneg_left hy (pow_nonneg hy0 m)

theorem step_algebra (Mx ℓ s r x U lV K c : ℝ) (a : ℕ) (hs1 : 1 ≤ s) (hsℓ : s ^ 2 = ℓ)
    (hrs : r ^ 2 = s) (hr : 1 ≤ r) (hlV0 : 0 ≤ lV) (hlV : lV ≤ r) (hU : U ≤ x / s ^ a)
    (hx : 0 ≤ x) (hK : 0 ≤ K) (hc : 0 ≤ c)
    (hcore : Mx * ℓ ≤ (K * 2 ^ (2 * a + 4) / r ^ (2 * a + 4)) * x * (1 + ℓ) +
      2 * (c * 2 ^ a / s ^ a) * x * lV * (1 + lV) + U + (c * 2 ^ a / s ^ a) * x) :
    Mx ≤ (2 * K * 2 ^ (2 * a + 4) + 5 * c * 2 ^ a + 1) * x / s ^ (a + 1) := by
  have hs0 : 0 < s := by linarith
  have hsa : 0 < s ^ a := pow_pos hs0 a
  have hℓ : 0 < ℓ := by rw [← hsℓ]; positivity
  set Φ := x / s ^ a with hΦ
  have hΦ0 : 0 ≤ Φ := div_nonneg hx hsa.le
  have hrD : r ^ (2 * a + 4) = s ^ a * ℓ := by
    rw [show 2 * a + 4 = 2 * (a + 2) by ring, pow_mul, hrs, ← hsℓ]; ring
  have e1 : (K * 2 ^ (2 * a + 4) / r ^ (2 * a + 4)) * x * (1 + ℓ) ≤
      2 * K * 2 ^ (2 * a + 4) * Φ * s := by
    rw [hrD]
    have h1 : (1 + ℓ) / ℓ ≤ 2 * s := by
      rw [div_le_iff₀ hℓ]; nlinarith
    calc (K * 2 ^ (2 * a + 4) / (s ^ a * ℓ)) * x * (1 + ℓ)
        = K * 2 ^ (2 * a + 4) * Φ * ((1 + ℓ) / ℓ) := by rw [hΦ]; field_simp
      _ ≤ K * 2 ^ (2 * a + 4) * Φ * (2 * s) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have e2 : 2 * (c * 2 ^ a / s ^ a) * x * lV * (1 + lV) ≤ 4 * c * 2 ^ a * Φ * s := by
    have h1 : lV * (1 + lV) ≤ 2 * s := by rw [← hrs]; nlinarith
    calc 2 * (c * 2 ^ a / s ^ a) * x * lV * (1 + lV)
        = 2 * c * 2 ^ a * Φ * (lV * (1 + lV)) := by rw [hΦ]; field_simp
      _ ≤ 2 * c * 2 ^ a * Φ * (2 * s) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have e3 : U ≤ Φ * s := hU.trans (le_mul_of_one_le_right hΦ0 hs1)
  have e4 : (c * 2 ^ a / s ^ a) * x ≤ c * 2 ^ a * Φ * s := by
    calc (c * 2 ^ a / s ^ a) * x = c * 2 ^ a * Φ := by rw [hΦ]; field_simp
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hs1
  have htot : Mx * (s * s) ≤ (2 * K * 2 ^ (2 * a + 4) + 5 * c * 2 ^ a + 1) * Φ * s := by
    rw [show s * s = ℓ by rw [← hsℓ]; ring]; nlinarith
  rw [show (2 * K * 2 ^ (2 * a + 4) + 5 * c * 2 ^ a + 1) * x / s ^ (a + 1) =
    (2 * K * 2 ^ (2 * a + 4) + 5 * c * 2 ^ a + 1) * Φ * s / (s * s) by
      rw [hΦ, pow_succ]; field_simp; ring]
  rw [le_div_iff₀ (by positivity)]
  exact htot

/-- **One bootstrap step**: gain a factor `√log x`. -/
theorem goodExp_succ (a : ℕ) (h : GoodExp a) : GoodExp (a + 1) := by
  intro C'
  obtain ⟨c, x₀, hc, hM⟩ := h (C' + 1)
  obtain ⟨K, T₀, hK, hP⟩ := psi_bound (4 * C' + 1) (2 * a + 4)
  set R : ℝ := max (max (max 2 (2 ^ (4 * C' + 1))) (max (2 * T₀) (2 * ((2 * a + 1).factorial : ℝ))))
    (max (2 * |x₀|) (2 ^ (C' + 1))) with hRdef
  have hR1 : 2 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
  have hR2 : (2 : ℝ) ^ (4 * C' + 1) ≤ R :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hR3 : 2 * T₀ ≤ R :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
  have hR4 : 2 * ((2 * a + 1).factorial : ℝ) ≤ R :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
  have hR5 : 2 * |x₀| ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR6 : (2 : ℝ) ^ (C' + 1) ≤ R := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨2 * K * 2 ^ (2 * a + 4) + 5 * c * 2 ^ a + 1, Real.exp (R ^ 4), by positivity, ?_⟩
  intro x hx q hq χ hχ hqx
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos _) hx
  set ℓ := Real.log x with hℓ
  have hℓR : R ^ 4 ≤ ℓ := by rw [hℓ, Real.le_log_iff_exp_le hxpos]; exact hx
  have hℓ0 : 0 ≤ ℓ := le_trans (by positivity) hℓR
  set s := Real.sqrt ℓ with hsdef
  set r := Real.sqrt s with hrdef
  have hs2 : s ^ 2 = ℓ := Real.sq_sqrt hℓ0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = s := Real.sq_sqrt hs0
  have hsR : R ^ 2 ≤ s := by
    have := Real.sqrt_le_sqrt hℓR
    rwa [show R ^ 4 = (R ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)] at this
  have hrR : R ≤ r := by
    have := Real.sqrt_le_sqrt hsR
    rwa [Real.sqrt_sq (by linarith)] at this
  have hrr : 2 ≤ r := le_trans hR1 hrR
  have hℓr : ℓ = r ^ 4 := by rw [← hs2, ← hr2]; ring
  have hrℓ : r ≤ ℓ := by
    rw [hℓr]
    have : (1 : ℝ) ≤ r ^ 3 := one_le_pow₀ (by linarith)
    calc r = r * 1 := by ring
      _ ≤ r * r ^ 3 := mul_le_mul_of_nonneg_left this (by linarith)
      _ = r ^ 4 := by ring
  have hs1 : 1 ≤ s := by rw [← hr2]; nlinarith
  obtain ⟨hV1, hV2, hV3, hlV1, hlV2⟩ := scale_V r hrr
  obtain ⟨hlogU, hU1'⟩ := scale_logU x r hrr hℓr
  set V := ⌊Real.exp r⌋₊ with hVdef
  obtain ⟨hUV, hVx, hUx, -, hU2⟩ := scale_U x V (by omega)
  set U := x / V with hUdef
  have hVpos : (0 : ℝ) < V := by
    have : (2 : ℝ) ≤ V := by exact_mod_cast hV3
    linarith
  have hx0 : (0 : ℝ) ≤ x := hxpos.le
  -- the `M`-hypothesis above `U`
  have hM' : ∀ t, U ≤ t → t ≤ x → ‖Mf (muChi χ) t‖ ≤ (c * 2 ^ a / s ^ a) * t := by
    intro t ht1 _
    have hUpos : (0 : ℝ) < U := by exact_mod_cast hU1'
    have hUt : (U : ℝ) ≤ t := by exact_mod_cast ht1
    have htpos : (0 : ℝ) < t := by linarith
    have hlt : ℓ / 2 ≤ Real.log t := hlogU.trans (Real.log_le_log hUpos hUt)
    have hx0t : x₀ ≤ t := by
      have h1 := Real.log_le_sub_one_of_pos htpos
      have h2 := le_abs_self x₀
      linarith
    have hqt : (q : ℝ) ≤ Real.log t ^ (C' + 1) := by
      have h1 := pow_le_half_pow ℓ C' (by linarith)
      exact hqx.trans (h1.trans (pow_le_pow_left₀ (by positivity) hlt _))
    have hb := hM t hx0t q hq χ hχ hqt
    have hsq : s / 2 ≤ Real.sqrt (Real.log t) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith
    have hpow : (s / 2) ^ a ≤ Real.sqrt (Real.log t) ^ a :=
      pow_le_pow_left₀ (by positivity) hsq a
    have hs2pos : 0 < (s / 2) ^ a := by positivity
    calc ‖Mf (muChi χ) t‖ ≤ c * t / Real.sqrt (Real.log t) ^ a := hb
      _ ≤ c * t / (s / 2) ^ a := div_le_div_of_nonneg_left (by positivity) hs2pos hpow
      _ = (c * 2 ^ a / s ^ a) * t := by rw [div_pow]; field_simp
  -- the `ψ`-input above `V`
  have hP' : ∀ t, V ≤ t → t ≤ x →
      ‖Mf (lamChi χ) t‖ ≤ (K * 2 ^ (2 * a + 4) / r ^ (2 * a + 4)) * t := by
    intro t ht1 _
    have hVt : (V : ℝ) ≤ t := by exact_mod_cast ht1
    have hlt : r / 2 ≤ Real.log t := hlV1.trans (Real.log_le_log hVpos hVt)
    have hT : T₀ ≤ t := by
      have := Real.add_one_le_exp r
      linarith
    have hqt : (q : ℝ) ≤ Real.log t ^ (4 * C' + 1) := by
      have h1 := pow_le_half_pow r (4 * C') (by linarith)
      have h2 : ℓ ^ C' = r ^ (4 * C') := by rw [hℓr, ← pow_mul]
      rw [h2] at hqx
      exact hqx.trans (h1.trans (pow_le_pow_left₀ (by positivity) hlt _))
    have hb := hP t hT q hq χ hχ hqt
    have hpow : (r / 2) ^ (2 * a + 4) ≤ Real.log t ^ (2 * a + 4) :=
      pow_le_pow_left₀ (by positivity) hlt _
    have hr2pos : 0 < (r / 2) ^ (2 * a + 4) := by positivity
    calc ‖Mf (lamChi χ) t‖ ≤ K * t / Real.log t ^ (2 * a + 4) := hb
      _ ≤ K * t / (r / 2) ^ (2 * a + 4) :=
          div_le_div_of_nonneg_left (by positivity) hr2pos hpow
      _ = _ := by rw [div_pow]; field_simp
  have hcore := core_bound (muChi χ) (lamChi χ) x U V hUV hUx hVx (norm_muChi_le χ)
    (norm_lamChi_le χ) (muChi_log_sum q χ x) _ _ (by positivity) (by positivity) hM' hP'
  have hsV : s ^ a ≤ V := by
    have := exp_ge_two_pow (2 * a) r (by linarith)
    rw [← hr2, ← pow_mul]
    linarith
  have hUs : (U : ℝ) ≤ x / s ^ a :=
    hU2.trans (div_le_div_of_nonneg_left hx0 (by positivity) hsV)
  exact step_algebra _ ℓ s r x U _ K c a hs1 hs2 hr2 (by linarith)
    (Real.log_natCast_nonneg V) hlV2 hUs hx0 hK hc hcore

end Goldbach1745928.V7.Transfer.MobSW

namespace Goldbach1745928.V7.Transfer.MobSW

theorem goodExp_all (a : ℕ) : GoodExp a := by
  induction a with
  | zero => exact goodExp_zero
  | succ a ih => exact goodExp_succ a ih

end Goldbach1745928.V7.Transfer.MobSW
