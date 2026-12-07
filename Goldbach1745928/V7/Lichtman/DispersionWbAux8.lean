import Goldbach1745928.V7.Lichtman.DispersionWbAux7
import Goldbach1745928.V7.Lichtman.DispersionDivMoment
import Goldbach1745928.V7.Lichtman.DispersionUVAux3

/-! # Aux for `LeafWbad`: size facts from `CoreScales` -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- `|a| ≤ x √x` and `c₀² x √x ≤ x²` give `|a| ≤ (MN)²`. -/
theorem wb_a_le {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε : ε < 1)
    (hs : CoreScales ε c₀ x N M Q E F S R a) (hc4 : c₀ ^ 4 ≤ x) :
    |(a : ℝ)| ≤ (M * N) ^ 2 := by
  have hx0 : 0 < x := by linarith
  have hc0 : 0 ≤ c₀ := c0_nonneg hx hs
  have h1 : x ^ (1 + ε / 4) ≤ x ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have h2 : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx0.le (by norm_num)]; norm_num
  have hsq : c₀ ^ 2 ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le; nlinarith
  have hxa := hs.ha
  have hMN : x ≤ c₀ * (M * N) := by have := hs.hx₁; linarith [mul_comm N M]
  have hMN0 : 0 ≤ M * N := by have := hs.hN; have := hs.hM; positivity
  have h3 : x ^ 2 ≤ c₀ ^ 2 * (M * N) ^ 2 := by
    have := pow_le_pow_left₀ hx0.le hMN 2; nlinarith
  have hsx : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have h4 : c₀ ^ 2 * (x * Real.sqrt x) ≤ x ^ 2 := by
    have : c₀ ^ 2 * (x * Real.sqrt x) ≤ Real.sqrt x * (x * Real.sqrt x) :=
      mul_le_mul_of_nonneg_right hsq (by positivity)
    have e : Real.sqrt x * (x * Real.sqrt x) = x ^ 2 := by
      have := Real.mul_self_sqrt hx0.le; nlinarith
    linarith
  -- c₀² |a| ≤ c₀² (MN)²
  by_cases hc : c₀ = 0
  · have := hs.hx₁; rw [hc] at this; linarith
  have hc2 : 0 < c₀ ^ 2 := by positivity
  have : c₀ ^ 2 * |(a : ℝ)| ≤ c₀ ^ 2 * (M * N) ^ 2 := by
    have : |(a : ℝ)| ≤ x * Real.sqrt x := by linarith
    nlinarith
  exact le_of_mul_le_mul_left this hc2

/-- `N/(QEF) ≥ x^{ε/2}`. -/
theorem wb_V_ge {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hs : CoreScales ε c₀ x N M Q E F S R a) : x ^ (ε / 2) ≤ N / (Q * E * F) := by
  have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF
  have hx0 : 0 < x := by linarith
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
  have h1 : Q * x ^ ε < N := by have := hs.hQN; rwa [lt_div_iff₀ hxe] at this
  have h2 := hs.hEF
  rw [le_div_iff₀ (by positivity)]
  have e : x ^ (ε / 2) * x ^ (ε / 1000) ≤ x ^ ε := by
    rw [← Real.rpow_add hx0]; exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hxa : 0 ≤ x ^ (ε / 2) := (Real.rpow_pos_of_pos hx0 _).le
  calc x ^ (ε / 2) * (Q * E * F) = Q * (x ^ (ε / 2) * (E * F)) := by ring
    _ ≤ Q * (x ^ (ε / 2) * x ^ (ε / 1000)) := by gcongr
    _ ≤ Q * x ^ ε := by gcongr
    _ ≤ N := h1.le

/-- `ω(n₁), ω(|X₁|) ≤ 4 log x`. -/
theorem wb_W {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 16 ≤ x) (hε : ε < 1)
    (hs : CoreScales ε c₀ x N M Q E F S R a) (hc : 12 * c₀ ≤ x) :
    ∀ ℓ m n₁ : ℕ, m ∈ mRange M → n₁ ∈ dyadic N → wbA a ℓ m n₁ →
      (n₁.primeFactors.card : ℝ) ≤ 4 * Real.log x ∧
        ((wbX a m n₁).natAbs.primeFactors.card : ℝ) ≤ 4 * Real.log x := by
  intro ℓ m n₁ hm hn hA
  have hx0 : 0 < x := by linarith
  have hN := hs.hN; have hM := hs.hM
  have hNM := hs.hx₂
  have hn' := (mem_dyadic (by linarith)).mp hn
  have hm' : (m : ℝ) ≤ 3 * M := by
    unfold mRange at hm
    exact (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hm).2
  have hc0 : 0 ≤ c₀ := c0_nonneg (by linarith) hs
  have hlog2 : 2 * Real.log x = Real.log (x ^ 2) := by rw [Real.log_pow]; push_cast; ring
  have hn1 : 1 ≤ n₁ := by
    have : (1 : ℝ) < n₁ := by linarith
    exact_mod_cast this.le
  constructor
  · refine (wb_card_primeFactors_le hn1).trans ?_
    have : (n₁ : ℝ) ≤ x ^ 2 := by nlinarith
    have := Real.log_le_log (by positivity) this
    linarith
  · have hX : 1 ≤ (wbX a m n₁).natAbs := Nat.one_le_iff_ne_zero.mpr
      (Int.natAbs_ne_zero.mpr hA.2.1)
    refine (wb_card_primeFactors_le hX).trans ?_
    have hXle : ((wbX a m n₁).natAbs : ℝ) ≤ x ^ 2 := by
      rw [Nat.cast_natAbs, Int.cast_abs]
      unfold wbX
      push_cast
      have hmn : (m : ℝ) * n₁ ≤ 6 * (M * N) := by
        have := mul_le_mul hm' hn'.2 (Nat.cast_nonneg _) (by linarith); nlinarith
      have ha := hs.ha
      have h1 : x ^ (1 + ε / 4) ≤ x ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hx0.le (by norm_num)]; norm_num
      have hs4 : 4 ≤ Real.sqrt x := by
        apply Real.le_sqrt_of_sq_le; linarith
      have hsx : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      have h3 : x * Real.sqrt x ≤ x ^ 2 / 2 := by nlinarith
      have h4 : |(m : ℝ) * n₁ - a| ≤ (m : ℝ) * n₁ + |(a : ℝ)| := by
        have := abs_sub (((m : ℝ) * n₁)) (a : ℝ)
        rwa [abs_of_nonneg (show (0 : ℝ) ≤ (m : ℝ) * n₁ by positivity)] at this
      nlinarith
    have := Real.log_le_log (by exact_mod_cast hX) hXle
    linarith

theorem wb_rpow_pow {L : ℝ} (hL : 0 < L) (τ : ℝ) (n : ℕ) : (L ^ τ) ^ n = L ^ (n * τ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le, mul_comm]

theorem wb_h1 {L τ A c₀ V : ℝ} (hL : 1 ≤ L) (_hc0 : 0 ≤ c₀)
    (hE : 432 * c₀ ^ 2 * L ^ (4 * τ + 2 * A + 1) ≤ V) :
    48 * (L ^ τ) ^ 4 * (1 + 2 * (4 * L)) * c₀ ^ 2 * L ^ (2 * A) ≤ V := by
  have hL0 : 0 < L := by linarith
  rw [wb_rpow_pow hL0]
  have e : L ^ (4 * τ + 2 * A + 1) = L ^ ((4 : ℕ) * τ) * L ^ (2 * A) * L := by
    rw [Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]; push_cast; ring
  rw [e] at hE
  have hX : 0 ≤ L ^ ((4 : ℕ) * τ) := (Real.rpow_pos_of_pos hL0 _).le
  have hY : 0 ≤ L ^ (2 * A) := (Real.rpow_pos_of_pos hL0 _).le
  have h9 : 1 + 2 * (4 * L) ≤ 9 * L := by linarith
  have := mul_le_mul_of_nonneg_left h9
    (show 0 ≤ 48 * L ^ ((4 : ℕ) * τ) * c₀ ^ 2 * L ^ (2 * A) by positivity)
  nlinarith

theorem wb_h2 {L τ A Cl c₀ z : ℝ} (hL : 1 ≤ L) (_hc0 : 0 ≤ c₀) (hz : 0 < z)
    (hcl : 4 * τ + 2 * A + 1 ≤ Cl) (hL192 : 192 * c₀ ^ 2 ≤ L)
    (hE : 768 * c₀ ^ 2 * L ^ (4 * τ + 2 * A + 1) ≤ z) :
    48 * (L ^ τ) ^ 4 * (2 / L ^ Cl + 2 * (4 * L) / z) * c₀ ^ 2 * L ^ (2 * A) ≤ 1 := by
  have hL0 : 0 < L := by linarith
  rw [wb_rpow_pow hL0]
  set X := L ^ ((4 : ℕ) * τ) * L ^ (2 * A) with hX
  have hX0 : 0 ≤ X := by positivity
  have e1 : L ^ (4 * τ + 2 * A + 1) = X * L := by
    rw [hX, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]; push_cast; ring
  have hLC : 0 < L ^ Cl := Real.rpow_pos_of_pos hL0 _
  have e2 : X * L ≤ L ^ Cl := by
    rw [← e1]; exact Real.rpow_le_rpow_of_exponent_le hL hcl
  have t1 : 96 * c₀ ^ 2 * X / L ^ Cl ≤ 1 / 2 := by
    rw [div_le_iff₀ hLC]
    have : 96 * c₀ ^ 2 * X * L ≤ 96 * c₀ ^ 2 * L ^ Cl :=
      by nlinarith
    have : 96 * c₀ ^ 2 * X * 2 ≤ X * L := by nlinarith
    nlinarith
  have t2 : 384 * c₀ ^ 2 * (X * L) / z ≤ 1 / 2 := by
    rw [div_le_iff₀ hz]; rw [e1] at hE; nlinarith
  have e3 : 48 * L ^ ((4 : ℕ) * τ) * (2 / L ^ Cl + 2 * (4 * L) / z) * c₀ ^ 2 * L ^ (2 * A) =
      96 * c₀ ^ 2 * X / L ^ Cl + 384 * c₀ ^ 2 * (X * L) / z := by
    rw [hX]; field_simp; ring
  rw [e3]; linarith

theorem wb_h3 {L τ A K C₉ c₀ Λ : ℝ} (hL : 1 ≤ L) (hC₉ : 0 ≤ C₉) (_hc0 : 0 ≤ c₀)
    (hτ : 2 * τ = K + 2 * A + 1) (hΛ : Λ ≤ 2 ^ K * L ^ K)
    (hB : 4 * C₉ * c₀ ^ 2 * 2 ^ K ≤ L) :
    4 * C₉ * Λ * c₀ ^ 2 * L ^ (2 * A) ≤ (L ^ τ) ^ 2 := by
  have hL0 : 0 < L := by linarith
  rw [wb_rpow_pow hL0]
  have e : L ^ ((2 : ℕ) * τ) = L ^ K * L ^ (2 * A) * L := by
    push_cast; rw [hτ, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
  rw [e]
  have hK0 : 0 ≤ L ^ K := (Real.rpow_pos_of_pos hL0 _).le
  have hA0 : 0 ≤ L ^ (2 * A) := (Real.rpow_pos_of_pos hL0 _).le
  have h1 : 4 * C₉ * Λ * c₀ ^ 2 * L ^ (2 * A) ≤
      4 * C₉ * (2 ^ K * L ^ K) * c₀ ^ 2 * L ^ (2 * A) := by
    have := mul_le_mul_of_nonneg_left hΛ
      (show 0 ≤ 4 * C₉ * c₀ ^ 2 * L ^ (2 * A) by positivity)
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left hB (show 0 ≤ L ^ K * L ^ (2 * A) by positivity)
  nlinarith

-- PLACEHOLDER_WB8

end

end Goldbach1745928.V7.Lichtman
