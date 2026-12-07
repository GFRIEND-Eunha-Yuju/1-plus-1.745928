import Goldbach1745928.V7.Spectral.LargeSieveHoloM1
import Goldbach1745928.V7.Spectral.LargeSieveHoloK1c

/-!
# Holomorphic strong large sieve, medium moduli M3: the kernel split for `hB` (owner: yuju2)

`hB C holoKer = -(2/π)∫_0^{π/2} g(v) T(cos v)`, `T θ = hB C (sin(xθ))`, `T' θ = hB C (x cos(xθ))`;
`kernel_split` at `v₀ = 1`: if `‖T θ‖ ≤ L` and `‖T' θ‖ ≤ D` on `[0,1]`, then
`‖hB C holoKer‖ ≤ CM (L + D)` with an absolute constant `CM`.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

namespace HM

variable {q : ℕ} {σ : SL2R} {N : ℝ} {a : ℕ → ℂ} {C : Finset ℝ}

lemma hB_integral (ψ : ℝ → ℝ → ℂ) (hψ : ∀ x, Continuous (ψ x)) (a0 b0 : ℝ) :
    hB q σ N a C (fun x => ∫ v in a0..b0, ψ x v) =
      ∫ v in a0..b0, hB q σ N a C (fun x => ψ x v) := by
  unfold hB
  set X : ℝ → ℕ → ℕ → ℝ := fun γ m n => 4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ
  have hc : ∀ γ : ℝ, ∀ m n : ℕ, Continuous fun v => conj (a m) * a n *
      ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * ψ (X γ m n) v) :=
    fun _ _ _ => continuous_const.mul (continuous_const.mul (hψ _))
  rw [intervalIntegral.integral_finsetSum fun γ _ =>
    (continuous_finsetSum _ fun m _ => continuous_finsetSum _ fun n _ =>
      hc γ m n).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [intervalIntegral.integral_finsetSum fun m _ =>
    (continuous_finsetSum _ fun n _ => hc γ m n).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [intervalIntegral.integral_finsetSum fun n _ => (hc γ m n).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

lemma hB_holoKer (n : ℕ) (K : ℝ) :
    hB q σ N a C (holoKer (holoS n) (holoWt K)) =
      -(2 / Real.pi : ℂ) * ∫ v in (0 : ℝ)..(Real.pi / 2),
        ((holoG (holoS n) (holoWt K) v : ℝ) : ℂ) *
          hB q σ N a C (fun x => ((Real.sin (x * Real.cos v) : ℝ) : ℂ)) := by
  have e : holoKer (holoS n) (holoWt K) = fun x => -(2 / Real.pi : ℂ) *
      ∫ v in (0 : ℝ)..(Real.pi / 2),
        ((Real.sin (x * Real.cos v) * holoG (holoS n) (holoWt K) v : ℝ) : ℂ) :=
    funext fun x => holoKer_real _ (holoS_spec n) _ x
  rw [e, hB_smul, hB_integral (fun x v =>
      ((Real.sin (x * Real.cos v) * holoG (holoS n) (holoWt K) v : ℝ) : ℂ)) (fun x => by
        have := holoG_cont (holoS n) (holoWt K); fun_prop)]
  congr 1
  refine intervalIntegral.integral_congr fun v _ => ?_
  rw [← hB_smul]
  congr 1
  ext x; push_cast; ring

lemma hasDerivAt_hB_sin (θ : ℝ) :
    HasDerivAt (fun θ => hB q σ N a C (fun x => ((Real.sin (x * θ) : ℝ) : ℂ)))
      (hB q σ N a C (fun x => ((x * Real.cos (x * θ) : ℝ) : ℂ))) θ := by
  have hx : ∀ x : ℝ, HasDerivAt (fun θ => ((Real.sin (x * θ) : ℝ) : ℂ))
      ((x * Real.cos (x * θ) : ℝ) : ℂ) θ := by
    intro x
    have h := ((hasDerivAt_id θ).const_mul x).sin.ofReal_comp
    refine h.congr_deriv ?_
    simp only [id]; push_cast; ring
  unfold hB
  refine HasDerivAt.fun_sum fun γ _ => ?_
  refine HasDerivAt.fun_sum fun m _ => ?_
  refine HasDerivAt.fun_sum fun n _ => ?_
  exact ((hx _).const_mul _).const_mul _

/-- The absolute constant of the split at `v₀ = 1`. -/
def CM : ℝ := 2 / Real.pi * ((Real.sqrt 3 * Real.exp 1 ^ 2 * (Real.pi / 2) +
    2 * Real.exp 1 ^ 3 * (Real.pi / 2) ^ 2 * Real.sqrt 6) + 2 * Real.exp 1 ^ 3 +
    2 * Real.exp 1 ^ 3 * (Real.pi / 2) ^ 2 * Real.sqrt (3 * Real.pi / 2) * 2)

lemma CM_nonneg : 0 ≤ CM := by unfold CM; have := Real.pi_pos; positivity

lemma hB_holoKer_le {K : ℝ} (hK : 1 ≤ K) (n : ℕ) (hn : (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1)
    {L D : ℝ} (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hT : ∀ θ, 0 ≤ θ → θ ≤ 1 → ‖hB q σ N a C (fun x => ((Real.sin (x * θ) : ℝ) : ℂ))‖ ≤ L)
    (hT' : ∀ θ, 0 ≤ θ → θ ≤ 1 →
      ‖hB q σ N a C (fun x => ((x * Real.cos (x * θ) : ℝ) : ℂ))‖ ≤ D) :
    ‖hB q σ N a C (holoKer (holoS n) (holoWt K))‖ ≤ CM * (L + D) := by
  set T : ℝ → ℂ := fun θ => hB q σ N a C (fun x => ((Real.sin (x * θ) : ℝ) : ℂ)) with hTd
  set T' : ℝ → ℂ := fun θ => hB q σ N a C (fun x => ((x * Real.cos (x * θ) : ℝ) : ℂ)) with hT'd
  have hd : ∀ θ, HasDerivAt T (T' θ) θ := fun θ => hasDerivAt_hB_sin θ
  have hTc : Continuous T := continuous_iff_continuousAt.2 fun θ => (hd θ).continuousAt
  have hT0 : T 0 = 0 := by
    simp only [hTd, mul_zero, Real.sin_zero, Complex.ofReal_zero]
    unfold hB; simp
  have hT1 : ∀ θ, 0 < θ → θ ≤ 1 → ‖T θ‖ ≤ Real.sqrt (3 / θ) * L := by
    intro θ h0 h1
    have hs : 1 ≤ Real.sqrt (3 / θ) := Real.one_le_sqrt.mpr (by rw [le_div_iff₀ h0]; linarith)
    calc ‖T θ‖ ≤ L := hT θ h0.le h1
      _ ≤ _ := le_mul_of_one_le_left hL hs
  have hT2 : ∀ θ, 1 / 2 ≤ θ → θ ≤ 1 → ‖T' θ‖ ≤ D := fun θ h0 h1 => hT' θ (by linarith) h1
  have hks := HK1.kernel_split hK n hn T T' hTc hd hL hD hT1 hT2 one_pos le_rfl hT0
  rw [hB_holoKer, norm_mul]
  have hpi := Real.pi_pos
  have hn2 : ‖-(2 / Real.pi : ℂ)‖ = 2 / Real.pi := by
    rw [norm_neg, norm_div]; simp [abs_of_pos hpi]
  rw [hn2]
  calc 2 / Real.pi * ‖∫ v in (0 : ℝ)..(Real.pi / 2), ((holoG (holoS n) (holoWt K) v : ℝ) : ℂ) *
        T (Real.cos v)‖
      ≤ 2 / Real.pi * ((Real.sqrt 3 * Real.exp 1 ^ 2 * (Real.pi / 2) + 2 * Real.exp 1 ^ 3 *
          (Real.pi / 2) ^ 2 * Real.sqrt 6) * L / 1 + 2 * Real.exp 1 ^ 3 * D * 1 +
          2 * Real.exp 1 ^ 3 * (Real.pi / 2) ^ 2 * Real.sqrt (3 * Real.pi / 2) * L * 2) := by
        gcongr
    _ ≤ CM * (L + D) := by
        unfold CM
        set c1 := Real.sqrt 3 * Real.exp 1 ^ 2 * (Real.pi / 2) + 2 * Real.exp 1 ^ 3 *
          (Real.pi / 2) ^ 2 * Real.sqrt 6
        set c2 := 2 * Real.exp 1 ^ 3
        set c3 := 2 * Real.exp 1 ^ 3 * (Real.pi / 2) ^ 2 * Real.sqrt (3 * Real.pi / 2)
        have h1 : 0 ≤ c1 := by positivity
        have h2 : 0 ≤ c2 := by positivity
        have h3 : 0 ≤ c3 := by positivity
        have hp : 0 ≤ 2 / Real.pi := by positivity
        rw [div_one, mul_one]
        have : c1 * L + c2 * D + c3 * L * 2 ≤ (c1 + c2 + c3 * 2) * (L + D) := by nlinarith
        calc 2 / Real.pi * (c1 * L + c2 * D + c3 * L * 2)
            ≤ 2 / Real.pi * ((c1 + c2 + c3 * 2) * (L + D)) := by gcongr
          _ = _ := by ring

end HM

end Goldbach1745928.V7.Spectral
