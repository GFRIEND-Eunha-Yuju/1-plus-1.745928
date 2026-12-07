import Goldbach1745928.V7.Spectral.Thm102AssmDefs

/-!
# Thm 10.2 assembly, regular leaf: helper lemmas (owner: yuju)

Size facts from `AsCtx` and the `log`-bound for the Bessel scale `Zh`.
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral
namespace Thm102S

/-- Size facts extracted from `AsCtx` (`Y = 2X`). -/
lemma asCtx_facts {a : ℤ} {C D N R S ε0 M : ℝ} (h : AsCtx a C D N R S ε0 M) :
    0 < C ∧ 0 < M ∧ 0 < N ∧ 0 < R ∧ 0 < S ∧ 1 ≤ 2 * asX a C D N R S ∧
    M ≤ (2 * asX a C D N R S) * (2 * asX a C D N R S) ∧ N ≤ 2 * asX a C D N R S ∧
    asW a C M N R S ≤ 4 * (2 * asX a C D N R S) ^ 4 ∧
    1 ≤ asW a C M N R S * (2 * asX a C D N R S) ^ 3 := by
  obtain ⟨ha, hC, hD, hN, hR, hS, _, he01, hM, hMX⟩ := h
  have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha
  have hP : 1 ≤ |(a : ℝ)| * D * N * R :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le ha1 hD) hN) hR
  have hX : asX a C D N R S = C * S * (|(a : ℝ)| * D * N * R) := by unfold asX; ring
  have hCS0 : 0 ≤ C * S := by positivity
  have hCS : C * S ≤ asX a C D N R S := by rw [hX]; exact le_mul_of_one_le_right hCS0 hP
  set X := asX a C D N R S
  have hY1 : 1 ≤ 2 * X := by nlinarith
  have hX0 : 0 < X := by linarith
  -- `M ≤ X · 2X`
  have hXe : X ^ (2 * ε0) ≤ 2 * X := by
    calc X ^ (2 * ε0) ≤ (2 * X) ^ (2 * ε0) := Real.rpow_le_rpow hX0.le (by linarith) (by linarith)
      _ ≤ (2 * X) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      _ = 2 * X := Real.rpow_one _
  have hXe0 : 0 ≤ X ^ (2 * ε0) := Real.rpow_nonneg hX0.le _
  have hMY : M ≤ 2 * X * (2 * X) := by
    have h1 : C * S / D ≤ C * S := div_le_self hCS0 hD
    calc M ≤ C * S / D * X ^ (2 * ε0) := hMX
      _ ≤ X * (2 * X) := mul_le_mul (h1.trans hCS) hXe hXe0 hX0.le
      _ ≤ _ := by nlinarith
  -- `N ≤ 2X`, `|a| ≤ 2X`
  have hX' : X = N * (|(a : ℝ)| * C * D * R * S) := by rw [hX]; ring
  have hX'' : X = |(a : ℝ)| * (C * D * N * R * S) := by rw [hX]; ring
  have hq : 1 / 2 ≤ |(a : ℝ)| * C * D * R * S := by
    have : 1 ≤ |(a : ℝ)| * C * D * R :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le ha1 hC) hD) hR
    nlinarith
  have hq' : 1 / 2 ≤ C * D * N * R * S := by
    have : 1 ≤ C * D * N * R :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hC hD) hN) hR
    nlinarith
  have hNY : N ≤ 2 * X := by rw [hX']; nlinarith
  have hRY : R ≤ 2 * X := by
    have e1 : X = R * (|(a : ℝ)| * C * D * N * S) := by rw [hX]; ring
    have : 1 / 2 ≤ |(a : ℝ)| * C * D * N * S := by
      have : 1 ≤ |(a : ℝ)| * C * D * N :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le ha1 hC) hD) hN
      nlinarith
    rw [e1]; nlinarith
  have haY : |(a : ℝ)| ≤ 2 * X := by rw [hX'']; nlinarith
  have hS0 : 0 < S := by linarith
  refine ⟨by linarith, by linarith, by linarith, by linarith, hS0, hY1, hMY, hNY, ?_, ?_⟩
  · -- `W ≤ 4 (2X)^4`
    unfold asW
    have hden : 1 / 4 ≤ C ^ 2 * S ^ 2 * R := by
      have : 1 ≤ C ^ 2 := one_le_pow₀ hC
      have : 1 / 4 ≤ S ^ 2 := by nlinarith
      have : 1 / 4 ≤ C ^ 2 * S ^ 2 := by nlinarith
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    have h1 : |(a : ℝ)| * M * N ≤ 2 * X * (2 * X * (2 * X)) * (2 * X) :=
      mul_le_mul (mul_le_mul haY hMY (by linarith) (by linarith)) hNY (by linarith)
        (by positivity)
    have h2 : 0 ≤ (2 * X) ^ 4 := by positivity
    nlinarith
  · -- `1 ≤ W (2X)^3`
    unfold asW
    have hden : 0 < C ^ 2 * S ^ 2 * R := by positivity
    have hk : C ^ 2 * S ^ 2 * R ≤ X * X * (2 * X) := by
      have : C ^ 2 * S ^ 2 = (C * S) * (C * S) := by ring
      rw [this]
      exact mul_le_mul (mul_le_mul hCS hCS hCS0 hX0.le) (by nlinarith) (by linarith)
        (by positivity)
    have hn : 1 / 2 ≤ |(a : ℝ)| * M * N := by
      have : 1 ≤ |(a : ℝ)| * N := one_le_mul_of_one_le_of_one_le ha1 hN
      calc 1 / 2 ≤ 1 * M := by linarith
        _ ≤ (|(a : ℝ)| * N) * M := mul_le_mul_of_nonneg_right this (by linarith)
        _ = _ := by ring
    rw [div_mul_eq_mul_div, le_div_iff₀ hden]
    have hY3 : 0 ≤ (2 * X) ^ 3 := by positivity
    have h5 := mul_le_mul_of_nonneg_right hn hY3
    have h6 : X * X * (2 * X) = (2 * X) ^ 3 / 4 := by ring
    linarith

/-- `W ≤ Zh² ≤ 80 W` for `ℓ ≤ 2`. -/
lemma Zh_sq_bounds (a : ℤ) {C M N R S : ℝ} (hC : 0 < C) (hM : 0 ≤ M) (hN : 0 ≤ N) (hR : 0 < R)
    (hS : 0 < S) {ℓ : ℕ} (hℓ : ℓ ≤ 2) :
    asW a C M N R S ≤ Zh a C M N R S ℓ ^ 2 ∧ Zh a C M N R S ℓ ^ 2 ≤ 80 * asW a C M N R S := by
  have hsq := Zh_sq a hC hM hN hR hS ℓ
  have hW : 0 ≤ asW a C M N R S := by unfold asW; positivity
  have h4 : (1 : ℝ) ≤ 4 ^ ℓ := one_le_pow₀ (by norm_num)
  have h4' : (4 : ℝ) ^ ℓ ≤ 16 := by
    calc (4 : ℝ) ^ ℓ ≤ 4 ^ 2 := pow_le_pow_right₀ (by norm_num) hℓ
      _ = 16 := by norm_num
  have hpi : (1 : ℝ) ≤ Real.pi ^ 2 / 2 := by nlinarith [Real.pi_gt_three]
  have hpi' : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hc1 : 1 ≤ Real.pi ^ 2 / 2 * 4 ^ ℓ := by nlinarith
  have hc2 : Real.pi ^ 2 / 2 * 4 ^ ℓ ≤ 80 := by nlinarith [sq_nonneg Real.pi]
  unfold asW at hW ⊢
  rw [hsq]
  constructor <;> nlinarith

/-- `3 + |log z| ≤ (163 + 1/e) Y^{3e}` when `Y^{-3} ≤ z² ≤ 320 Y⁴`. -/
lemma log_scale_le {Y z e : ℝ} (hY : 1 ≤ Y) (hz : 0 < z) (he : 0 < e)
    (h1 : z ^ 2 ≤ 320 * Y ^ 4) (h2 : 1 ≤ z ^ 2 * Y ^ 3) :
    3 + |Real.log z| ≤ (163 + 1 / e) * Y ^ (3 * e) := by
  have hY0 : 0 < Y := by linarith
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hu : 2 * Real.log z ≤ 319 + 4 * Real.log Y := by
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at this
    have h320 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 320 by norm_num)
    push_cast at this; linarith
  have hl : 0 ≤ 2 * Real.log z + 3 * Real.log Y := by
    have := Real.log_nonneg h2
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
    push_cast at this; linarith
  have habs : |Real.log z| ≤ 160 + 2 * Real.log Y := by
    rw [abs_le]; constructor <;> linarith
  have hlog : Real.log Y ≤ Y ^ (3 * e) / (3 * e) := Real.log_le_rpow_div hY0.le (by positivity)
  have hp : 1 ≤ Y ^ (3 * e) := Real.one_le_rpow hY (by positivity)
  have h3 : 2 * (Y ^ (3 * e) / (3 * e)) = 2 / 3 * (1 / e * Y ^ (3 * e)) := by
    field_simp
  have h4 : 0 ≤ 1 / e * Y ^ (3 * e) := by positivity
  rw [add_mul]
  linarith

end Thm102S
end Goldbach1745928.V7.Spectral
