import Goldbach1745928.V7.Transfer.UpperCubeSum

/-!
# Upper certificate (A): the real arithmetic of one mark box

`good_box_arith`: combine `V·M⁺ ≤ Fv(1+θ)A/Z`, `V ≤ (1+θ)A/ξ`, `V(N^Z) ≥ (1-θ)A/Z`,
`V·P·V(N^Z) ≤ V²`, `Bd ≤ β` into
`md ≤ X·A·(Fv(1+θ)/Z + (1+θ)²β/ξ + θ(1+θ)²Z/((1-θ)ξ²))`.
`bad_box_arith`: the same with `M⁺ = P = 1`: `md ≤ X·A·(1+θ)(1 + θ + (1+θ)β)/ξ`.
-/

namespace Goldbach1745928.V7.Transfer

theorem VP_le {V VZ A θ ξ Z P : ℝ} (hV : 0 ≤ V) (hVZ0 : 0 < VZ) (hA : 0 < A) (hθ1 : θ < 1)
    (hθ0 : 0 ≤ θ) (hξ : 0 < ξ) (hZ : 0 < Z) (_hP0 : 0 ≤ P) (hVb : V ≤ (1 + θ) * A / ξ)
    (hVZ : (1 - θ) * A / Z ≤ VZ) (hP : V * P * VZ ≤ V ^ 2) :
    V * P ≤ (1 + θ) ^ 2 * A * Z / ((1 - θ) * ξ ^ 2) := by
  have h1 : V * P ≤ V ^ 2 / VZ := by rw [le_div_iff₀ hVZ0]; exact hP
  have h2 : V ^ 2 ≤ ((1 + θ) * A / ξ) ^ 2 := pow_le_pow_left₀ hV hVb 2
  have h3 : V ^ 2 / VZ ≤ ((1 + θ) * A / ξ) ^ 2 / ((1 - θ) * A / Z) := by
    have hpos : 0 < (1 - θ) * A / Z := by
      have : 0 < 1 - θ := by linarith
      positivity
    calc V ^ 2 / VZ ≤ ((1 + θ) * A / ξ) ^ 2 / VZ := div_le_div_of_nonneg_right h2 hVZ0.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hpos hVZ
  have h4 : ((1 + θ) * A / ξ) ^ 2 / ((1 - θ) * A / Z) =
      (1 + θ) ^ 2 * A * Z / ((1 - θ) * ξ ^ 2) := by
    have : (1 - θ) ≠ 0 := by linarith
    field_simp
  linarith

theorem good_box_arith {X V VZ A θ ξ Z Fv adm Bd P β md : ℝ} (hX : 0 ≤ X) (hV : 0 ≤ V)
    (hVZ0 : 0 < VZ) (hA : 0 < A) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hξ : 0 < ξ) (hZ : 0 < Z)
    (hBd0 : 0 ≤ Bd) (hP0 : 0 ≤ P) (hadm : V * adm ≤ Fv * ((1 + θ) * A / Z))
    (hVb : V ≤ (1 + θ) * A / ξ) (hVZ : (1 - θ) * A / Z ≤ VZ) (hP : V * P * VZ ≤ V ^ 2)
    (hBd : Bd ≤ β) (hmd : md ≤ X * (V * adm + (1 + θ) * V * Bd + θ * V * P)) :
    md ≤ X * A * (Fv * (1 + θ) / Z + (1 + θ) ^ 2 * β / ξ +
      θ * (1 + θ) ^ 2 * Z / ((1 - θ) * ξ ^ 2)) := by
  have hVP := VP_le hV hVZ0 hA hθ1 hθ0 hξ hZ hP0 hVb hVZ hP
  have hVBd : V * Bd ≤ (1 + θ) * A / ξ * β :=
    mul_le_mul hVb hBd hBd0 (by positivity)
  have e1 : Fv * ((1 + θ) * A / Z) = A * (Fv * (1 + θ) / Z) := by ring
  have e2 : (1 + θ) * ((1 + θ) * A / ξ * β) = A * ((1 + θ) ^ 2 * β / ξ) := by ring
  have e3 : θ * ((1 + θ) ^ 2 * A * Z / ((1 - θ) * ξ ^ 2)) =
      A * (θ * (1 + θ) ^ 2 * Z / ((1 - θ) * ξ ^ 2)) := by ring
  have hin : V * adm + (1 + θ) * V * Bd + θ * V * P ≤
      A * (Fv * (1 + θ) / Z + (1 + θ) ^ 2 * β / ξ + θ * (1 + θ) ^ 2 * Z / ((1 - θ) * ξ ^ 2)) := by
    have a2 : (1 + θ) * (V * Bd) ≤ (1 + θ) * ((1 + θ) * A / ξ * β) :=
      mul_le_mul_of_nonneg_left hVBd (by linarith)
    have a3 : θ * (V * P) ≤ θ * ((1 + θ) ^ 2 * A * Z / ((1 - θ) * ξ ^ 2)) :=
      mul_le_mul_of_nonneg_left hVP hθ0
    nlinarith
  calc md ≤ X * (V * adm + (1 + θ) * V * Bd + θ * V * P) := hmd
    _ ≤ X * (A * (Fv * (1 + θ) / Z + (1 + θ) ^ 2 * β / ξ +
        θ * (1 + θ) ^ 2 * Z / ((1 - θ) * ξ ^ 2))) := mul_le_mul_of_nonneg_left hin hX
    _ = _ := by ring

theorem bad_box_arith {X V A θ ξ Bd β md : ℝ} (hX : 0 ≤ X) (hθ0 : 0 ≤ θ)
    (hBd0 : 0 ≤ Bd) (hVb : V ≤ (1 + θ) * A / ξ) (hV : 0 ≤ V) (hBd : Bd ≤ β)
    (hmd : md ≤ X * (V * 1 + (1 + θ) * V * Bd + θ * V * 1)) :
    md ≤ X * ((1 + θ) * A / ξ) * (1 + θ + (1 + θ) * β) := by
  have hin : V * 1 + (1 + θ) * V * Bd + θ * V * 1 ≤ (1 + θ) * A / ξ * (1 + θ + (1 + θ) * β) := by
    have h1 : V * (1 + θ + (1 + θ) * Bd) ≤ (1 + θ) * A / ξ * (1 + θ + (1 + θ) * β) :=
      mul_le_mul hVb (by nlinarith) (by positivity) (le_trans hV hVb)
    nlinarith
  calc md ≤ _ := hmd
    _ ≤ X * ((1 + θ) * A / ξ * (1 + θ + (1 + θ) * β)) := mul_le_mul_of_nonneg_left hin hX
    _ = _ := by ring

end Goldbach1745928.V7.Transfer
