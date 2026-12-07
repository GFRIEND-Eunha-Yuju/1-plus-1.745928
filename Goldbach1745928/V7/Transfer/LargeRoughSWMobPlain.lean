import Goldbach1745928.V7.Transfer.LargeRoughSWGeneric

/-!
# `lem:rough-sw` helpers: plain Möbius discrepancies on intervals from prefix bounds

A Siegel–Walfisz bound for `μ` on prefixes `[1, y]` (the form of `mobius_sw`) gives the same
bound, doubled, for `(L, R]`.
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach1745928.V7.Transfer.RoughSW

theorem Icc_one_eq_Ioc (y : ℕ) : Icc 1 y = Ioc 0 y := by
  ext n; simp only [mem_Icc, mem_Ioc]; omega

theorem sum_Ioc_filter_eq (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℝ) {L R : ℕ}
    (h : L ≤ R) :
    ∑ n ∈ Ioc L R with P n, f n =
      (∑ n ∈ Icc 1 R with P n, f n) - ∑ n ∈ Icc 1 L with P n, f n := by
  rw [Icc_one_eq_Ioc, Icc_one_eq_Ioc, sum_filter, sum_filter, sum_filter,
    ← sum_Ioc_consecutive _ (Nat.zero_le L) h]
  ring

/-- The prefix-form hypothesis (the conclusion of `mobius_sw` at fixed `A, B`). -/
def MobPrefix (A B C X₀ : ℝ) : Prop :=
  ∀ X : ℝ, X₀ ≤ X → ∀ q a : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → a.Coprime q →
    ∀ y : ℕ, (y : ℝ) ≤ X →
      |(∑ n ∈ Icc 1 y with n ≡ a [MOD q], (μ n : ℝ)) -
          (1 / (q.totient : ℝ)) * ∑ n ∈ Icc 1 y with n.Coprime q, (μ n : ℝ)| ≤
        C * X / Real.log X ^ A

theorem pdisc_mob_le {A B C X₀ : ℝ} (hm : MobPrefix A B C X₀) {X : ℝ} (hX : X₀ ≤ X)
    {q r : ℕ} (hq : 1 ≤ q) (hqX : (q : ℝ) ≤ Real.log X ^ B) (hr : r.Coprime q) {L R : ℕ}
    (hRX : (R : ℝ) ≤ X) :
    |pdisc (fun n => (μ n : ℝ)) q r L R| ≤ 2 * (C * X / Real.log X ^ A) := by
  have h0 : 0 ≤ C * X / Real.log X ^ A := by
    have := hm X hX q r hq hqX hr 0 (le_trans (by simp) hRX)
    have e : Icc 1 0 = ∅ := rfl
    simpa [e] using this
  by_cases hLR : L ≤ R
  · unfold pdisc
    rw [sum_Ioc_filter_eq _ _ hLR, sum_Ioc_filter_eq _ _ hLR]
    have hR := hm X hX q r hq hqX hr R hRX
    have hL := hm X hX q r hq hqX hr L (le_trans (by exact_mod_cast hLR) hRX)
    have e : (∑ n ∈ Icc 1 R with n ≡ r [MOD q], (μ n : ℝ)) -
        (∑ n ∈ Icc 1 L with n ≡ r [MOD q], (μ n : ℝ)) -
        1 / (q.totient : ℝ) * ((∑ n ∈ Icc 1 R with n.Coprime q, (μ n : ℝ)) -
          ∑ n ∈ Icc 1 L with n.Coprime q, (μ n : ℝ)) =
        ((∑ n ∈ Icc 1 R with n ≡ r [MOD q], (μ n : ℝ)) -
          1 / (q.totient : ℝ) * ∑ n ∈ Icc 1 R with n.Coprime q, (μ n : ℝ)) -
        ((∑ n ∈ Icc 1 L with n ≡ r [MOD q], (μ n : ℝ)) -
          1 / (q.totient : ℝ) * ∑ n ∈ Icc 1 L with n.Coprime q, (μ n : ℝ)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith
  · have : Ioc L R = ∅ := Ioc_eq_empty (by omega)
    simp only [pdisc, this, filter_empty, sum_empty, mul_zero, sub_zero, abs_zero]
    linarith

theorem sum_inv_filter_le {Y : ℝ} (hY : 1 ≤ Y) (R : ℕ) :
    ∑ b ∈ Icc 1 R with ((b : ℕ) : ℝ) ≤ Y, (1 / (b : ℝ)) ≤ 1 + Real.log Y := by
  have h1 : {b ∈ Icc 1 R | ((b : ℕ) : ℝ) ≤ Y} ⊆ Icc 1 ⌊Y⌋₊ := by
    intro b hb
    rw [mem_filter, mem_Icc] at hb
    rw [mem_Icc]
    exact ⟨hb.1.1, Nat.le_floor hb.2⟩
  have h2 : ∑ b ∈ {b ∈ Icc 1 R | ((b : ℕ) : ℝ) ≤ Y}, (1 / (b : ℝ)) ≤
      ∑ b ∈ Icc 1 ⌊Y⌋₊, (1 / (b : ℝ)) :=
    sum_le_sum_of_subset_of_nonneg h1 (fun _ _ _ => by positivity)
  have h3 : ∑ b ∈ Icc 1 ⌊Y⌋₊, (1 / (b : ℝ)) = (harmonic ⌊Y⌋₊ : ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; simp [one_div]
  have h4 := harmonic_le_one_add_log ⌊Y⌋₊
  have hfl : (1 : ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast Nat.one_le_floor_iff _ |>.mpr hY
  have h5 : Real.log ⌊Y⌋₊ ≤ Real.log Y := Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
  linarith

/-- The plain Möbius discrepancy on `(L/b, R/b]` for `b ≤ U^{1/2}`, at scale `X = 2U/b`. -/
theorem mob_E_bound {A Cm Xm U : ℝ} (hm : MobPrefix (A + 2) (2 * A) Cm Xm) (hA : 0 < A)
    (hU0 : 0 < U) (hU4 : 4 ≤ Real.log U) (hXm : Xm ≤ 2 * U ^ (1 / 2 : ℝ)) {q r : ℕ}
    (hq : 1 ≤ q) (hqU : (q : ℝ) ≤ Real.log U ^ A) (hr : r.Coprime q) {L R b : ℕ}
    (hb : 1 ≤ b) (hbY : (b : ℝ) ≤ U ^ (1 / 2 : ℝ)) (hR : (R : ℝ) ≤ 2 * U) :
    |pdisc (fun n => (μ n : ℝ)) q r (L / b) (R / b)| ≤
      2 * max Cm 0 * (2 * U / b) / (1 / 2 * Real.log U) ^ (A + 2) := by
  set X := 2 * U / b
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have hY0 : 0 < U ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hU0 _
  have hUU : U ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) = U := by
    rw [← Real.rpow_add hU0]; norm_num
  have hXge : 2 * U ^ (1 / 2 : ℝ) ≤ X := by
    simp only [X]; rw [le_div_iff₀ hb0]
    nlinarith
  have hX0 : 0 < X := by positivity
  have hlogY : Real.log (U ^ (1 / 2 : ℝ)) = 1 / 2 * Real.log U := Real.log_rpow hU0 _
  have hlogX : 1 / 2 * Real.log U ≤ Real.log X := by
    rw [← hlogY]
    exact Real.log_le_log hY0 (by linarith)
  have hl0 : 0 < 1 / 2 * Real.log U := by linarith
  have hqX : (q : ℝ) ≤ Real.log X ^ (2 * A) := by
    refine hqU.trans ?_
    have h1 : Real.log U ≤ (1 / 2 * Real.log U) ^ 2 := by nlinarith
    have h2 : Real.log U ^ A ≤ ((1 / 2 * Real.log U) ^ 2) ^ A :=
      Real.rpow_le_rpow (by linarith) h1 hA.le
    have h3 : ((1 / 2 * Real.log U) ^ 2) ^ A ≤ (Real.log X ^ 2) ^ A :=
      Real.rpow_le_rpow (by positivity) (pow_le_pow_left₀ hl0.le hlogX 2) hA.le
    have h4 : (Real.log X ^ 2) ^ A = Real.log X ^ (2 * A) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    linarith
  have hRX : (((R / b : ℕ) : ℕ) : ℝ) ≤ X :=
    le_trans Nat.cast_div_le (div_le_div_of_nonneg_right hR hb0.le)
  have hmain := pdisc_mob_le hm (le_trans hXm hXge) hq hqX hr (L := L / b) hRX
  refine hmain.trans ?_
  have hpow : (1 / 2 * Real.log U) ^ (A + 2) ≤ Real.log X ^ (A + 2) :=
    Real.rpow_le_rpow hl0.le hlogX (by linarith)
  have hp0 : 0 < (1 / 2 * Real.log U) ^ (A + 2) := Real.rpow_pos_of_pos hl0 _
  have hC : Cm * X / Real.log X ^ (A + 2) ≤ max Cm 0 * X / (1 / 2 * Real.log U) ^ (A + 2) := by
    calc Cm * X / Real.log X ^ (A + 2) ≤ max Cm 0 * X / Real.log X ^ (A + 2) := by
          have := Real.rpow_nonneg (le_trans hl0.le hlogX) (A + 2)
          gcongr
          exact le_max_left Cm 0
      _ ≤ max Cm 0 * X / (1 / 2 * Real.log U) ^ (A + 2) := by
          apply div_le_div_of_nonneg_left (by positivity) hp0 hpow
  have e : 2 * max Cm 0 * X / (1 / 2 * Real.log U) ^ (A + 2) =
      2 * (max Cm 0 * X / (1 / 2 * Real.log U) ^ (A + 2)) := by ring
  rw [e]
  linarith

end Goldbach1745928.V7.Transfer.RoughSW
