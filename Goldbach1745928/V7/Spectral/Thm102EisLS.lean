import Goldbach1745928.V7.Spectral.Thm102Shell
import Goldbach1745928.V7.Spectral.ExceptionalDyadicInt
import Goldbach1745928.V7.Spectral.Thm102EisMeas

/-!
# Spectral layer, Theorem 10.2: Eisenstein large sieve against Bessel weights (owner: yuju)

Plan step (d5d): integral analogue of `shell_combine`, by rescaling `t ↦ K₀ t`
(`K₀ = max(2Z,1)`) and spec2's `dyadic_combine_lintegral` (no measurability needed).
-/

noncomputable section

open Finset MeasureTheory
open scoped ENNReal

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- Pointwise decay bound after rescaling (the `hv2` step of `shell_combine`). -/
lemma shell_decay {Cb Z t : ℝ} (hCb : 0 ≤ Cb) (hZ : 0 < Z) (hk1 : 1 ≤ t) :
    Cb * ((max (2 * Z) 1 * t) ^ (-(5 / 2 : ℝ)) + Z / (max (2 * Z) 1 * t) ^ 3) ≤
      Cb * (1 / (max (2 * Z) 1 ^ 2 * Real.sqrt (max (2 * Z) 1)) + Z / max (2 * Z) 1 ^ 3) /
        (t ^ 2 * Real.sqrt t) := by
  set K0 : ℝ := max (2 * Z) 1 with hK0
  have hK01 : 1 ≤ K0 := le_max_right _ _
  have hK0pos : 0 < K0 := by linarith
  have ht0 : 0 < t := by linarith
  have hκpos : 0 < K0 * t := by positivity
  rw [rpow_neg_five_halves hκpos]
  have hst : 1 ≤ Real.sqrt t := by rw [Real.one_le_sqrt]; exact hk1
  rw [Real.sqrt_mul hK0pos.le]
  have hpos1 : 0 < K0 ^ 2 * Real.sqrt K0 := by positivity
  have hpos2 : 0 < t ^ 2 * Real.sqrt t := by positivity
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hCb
  rw [add_div]
  gcongr ?_ + ?_
  · apply le_of_eq; field_simp
  · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : Real.sqrt t ≤ t := by
      have h1 := Real.sqrt_le_sqrt hk1
      have h2 := Real.sq_sqrt ht0.le
      nlinarith [Real.sqrt_nonneg t]
    have h3 : t ^ 2 * Real.sqrt t ≤ t ^ 3 := by
      have := mul_le_mul_of_nonneg_left hsq (sq_nonneg t)
      linarith [show t ^ 2 * t = t ^ 3 by ring]
    have : K0 ^ 3 * (t ^ 2 * Real.sqrt t) ≤ (K0 * t) ^ 3 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
    exact mul_le_mul_of_nonneg_left this hZ.le

/-- Numerics of `shell_combine`. -/
lemma shell_numerics {Cb Z Lc V : ℝ} (hCb : 0 ≤ Cb) (hZ : 0 < Z) (hLc : 0 ≤ Lc) (hV : 0 ≤ V) :
    (Cb * (1 + |Real.log Z|) / (1 + Z) + 16 * (Cb * (1 / (max (2 * Z) 1 ^ 2 *
      Real.sqrt (max (2 * Z) 1)) + Z / max (2 * Z) 1 ^ 3))) * (Lc * max (2 * Z) 1 ^ 2) *
      (1 + V / max (2 * Z) 1 ^ 2) ≤
      64 * Cb * (1 + |Real.log Z|) * (1 + Z + V / (1 + Z)) * Lc := by
  set K0 : ℝ := max (2 * Z) 1 with hK0
  have hK01 : 1 ≤ K0 := le_max_right _ _
  have hK0Z : 2 * Z ≤ K0 := le_max_left _ _
  have hK0pos : 0 < K0 := by linarith
  have hK0le : K0 ≤ 2 * (1 + Z) := max_le (by linarith) (by linarith)
  have hK0ge : (1 + Z) / 2 ≤ K0 := by
    rcases le_total (2 * Z) 1 with h | h
    · linarith
    · linarith
  set Lg : ℝ := 1 + |Real.log Z| with hLg
  have hLg1 : 1 ≤ Lg := by have := abs_nonneg (Real.log Z); linarith
  set A0 : ℝ := Cb * Lg / (1 + Z) with hA0
  set A : ℝ := Cb * (1 / (K0 ^ 2 * Real.sqrt K0) + Z / K0 ^ 3) with hA
  have hsK0 : 1 ≤ Real.sqrt K0 := by rw [Real.one_le_sqrt]; exact hK01
  -- numerics
  have e1 : (A0 + 16 * A) * (Lc * K0 ^ 2) * (1 + V / K0 ^ 2) =
      (A0 * K0 ^ 2 + 16 * A * K0 ^ 2 + A0 * V + 16 * A * V) * Lc := by
    field_simp; ring
  rw [e1]
  have b1 : A0 * K0 ^ 2 ≤ 4 * Cb * Lg * (1 + Z) := by
    rw [hA0, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have : K0 ^ 2 ≤ 4 * (1 + Z) ^ 2 := by nlinarith
    have hCL : 0 ≤ Cb * Lg := by positivity
    nlinarith
  have b2 : 16 * A * K0 ^ 2 ≤ 24 * Cb := by
    rw [hA]
    have h1 : 1 / (K0 ^ 2 * Real.sqrt K0) * K0 ^ 2 ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      nlinarith [sq_nonneg K0]
    have h2 : Z / K0 ^ 3 * K0 ^ 2 ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg K0]
    nlinarith
  have b3 : A0 * V = Cb * Lg * (V / (1 + Z)) := by rw [hA0]; ring
  have b4 : 16 * A * V ≤ 48 * Cb * (V / (1 + Z)) := by
    rw [hA]
    have h1 : 1 / (K0 ^ 2 * Real.sqrt K0) ≤ 2 / (1 + Z) := by
      calc 1 / (K0 ^ 2 * Real.sqrt K0) ≤ 1 / K0 := by
            apply one_div_le_one_div_of_le hK0pos
            have : K0 ≤ K0 ^ 2 := by nlinarith
            calc K0 ≤ K0 ^ 2 := this
              _ = K0 ^ 2 * 1 := by ring
              _ ≤ K0 ^ 2 * Real.sqrt K0 := by gcongr
        _ ≤ 2 / (1 + Z) := by
            rw [div_le_div_iff₀ hK0pos (by linarith)]; linarith
    have h2 : Z / K0 ^ 3 ≤ 1 / (1 + Z) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have e1 : Z * (1 + Z) ≤ (K0 / 2) * (2 * K0) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have e2 : K0 ^ 2 ≤ K0 ^ 3 := pow_le_pow_right₀ hK01 (by norm_num)
      calc Z * (1 + Z) ≤ (K0 / 2) * (2 * K0) := e1
        _ = K0 ^ 2 := by ring
        _ ≤ K0 ^ 3 := e2
        _ = 1 * K0 ^ 3 := by ring
    have hxy : 1 / (K0 ^ 2 * Real.sqrt K0) + Z / K0 ^ 3 ≤ 3 / (1 + Z) := by
      have e : 2 / (1 + Z) + 1 / (1 + Z) = 3 / (1 + Z) := by ring
      linarith [add_le_add h1 h2]
    calc 16 * (Cb * (1 / (K0 ^ 2 * Real.sqrt K0) + Z / K0 ^ 3)) * V
        ≤ 16 * (Cb * (3 / (1 + Z))) * V :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hxy hCb) (by norm_num)) hV
      _ = 48 * Cb * (V / (1 + Z)) := by ring
  have hVZ : 0 ≤ V / (1 + Z) := by positivity
  have hsum : A0 * K0 ^ 2 + 16 * A * K0 ^ 2 + A0 * V + 16 * A * V ≤
      64 * Cb * Lg * (1 + Z + V / (1 + Z)) := by
    have hCLg : Cb ≤ Cb * Lg := le_mul_of_one_le_right hCb hLg1
    have hX : 0 ≤ Cb * Lg := by positivity
    have hW : Cb * (V / (1 + Z)) ≤ Cb * Lg * (V / (1 + Z)) :=
      mul_le_mul_of_nonneg_right hCLg hVZ
    have p1 := mul_nonneg hX hZ.le
    have p2 := mul_nonneg hX hVZ
    have p3 := mul_nonneg hCb hVZ
    linarith
  exact mul_le_mul_of_nonneg_right hsum hLc

/-- Linear change of variables for lower Lebesgue integrals on `ℝ`. -/
lemma lintegral_comp_mul_pos (f : ℝ → ℝ≥0∞) {a : ℝ} (ha : 0 < a) :
    ∫⁻ r, f r = ENNReal.ofReal a * ∫⁻ t, f (a * t) := by
  have h := (measurableEmbedding_mulLeft₀ ha.ne').lintegral_map (μ := volume) f
  rw [Real.map_volume_mul_left ha.ne', lintegral_smul_measure] at h
  rw [← h, abs_of_pos (inv_pos.mpr ha), smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul ha.le,
    mul_inv_cancel₀ ha.ne', ENNReal.ofReal_one, one_mul]

/-- Set version on symmetric intervals. -/
lemma setLIntegral_comp_mul_pos (f : ℝ → ℝ≥0∞) {a K : ℝ} (ha : 0 < a) :
    ∫⁻ r in Set.Icc (-(K * a)) (K * a), f r =
      ENNReal.ofReal a * ∫⁻ t in Set.Icc (-K) K, f (a * t) := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
    lintegral_comp_mul_pos _ ha]
  congr 1
  refine lintegral_congr fun t => ?_
  have hiff : a * t ∈ Set.Icc (-(K * a)) (K * a) ↔ t ∈ Set.Icc (-K) K := by
    simp only [Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩; constructor <;> nlinarith
    · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  by_cases ht : t ∈ Set.Icc (-K) K
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (hiff.mpr ht)]
  · rw [Set.indicator_of_notMem ht, Set.indicator_of_notMem (fun h => ht (hiff.mp h))]

/-- (d5d) Integral analogue of `shell_combine`: a family of nonnegative functions with a
large sieve `∑_c ∫_{-K}^{K} F_c ≤ Lc(K²+V)`, against a weight `v` with Bessel-type bounds at
scale `Z`. -/
theorem eis_combine {ι : Type*} [Fintype ι] (F : ι → ℝ → ℝ≥0∞) (v : ℝ → ℝ)
    {Cb Z Lc V : ℝ} (hCb : 0 ≤ Cb) (hZ : 0 < Z) (hLc : 0 ≤ Lc) (hV : 0 ≤ V)
    (hv1 : ∀ r, v r ≤ Cb * (1 + |Real.log Z|) / (1 + Z))
    (hv2 : ∀ r, max (2 * Z) 1 ≤ |r| → v r ≤ Cb * (|r| ^ (-(5 / 2 : ℝ)) + Z / |r| ^ 3))
    (hLS : ∀ K : ℝ, 1 ≤ K →
      ∑ c, ∫⁻ r in Set.Icc (-K) K, F c r ≤ ENNReal.ofReal (Lc * (K ^ 2 + V))) :
    ∑ c, ∫⁻ r, F c r * ENNReal.ofReal (v r) ≤
      ENNReal.ofReal (64 * Cb * (1 + |Real.log Z|) * (1 + Z + V / (1 + Z)) * Lc) := by
  set K0 : ℝ := max (2 * Z) 1 with hK0
  have hK01 : 1 ≤ K0 := le_max_right _ _
  have hK0pos : 0 < K0 := by linarith
  have hLg : 0 ≤ 1 + |Real.log Z| := by positivity
  have key := dyadic_combine_lintegral (fun c t => ENNReal.ofReal K0 * F c (K0 * t))
    (fun t => v (K0 * t)) (A0 := Cb * (1 + |Real.log Z|) / (1 + Z))
    (A := Cb * (1 / (K0 ^ 2 * Real.sqrt K0) + Z / K0 ^ 3)) (Lc := Lc * K0 ^ 2)
    (V := V / K0 ^ 2) (by positivity) (by positivity) (by positivity) (by positivity)
    (fun t _ => hv1 _)
    (fun t ht => by
      have e : |K0 * t| = K0 * |t| := by rw [abs_mul, abs_of_pos hK0pos]
      have hb := hv2 (K0 * t) (by rw [e]; nlinarith)
      rw [e] at hb
      exact hb.trans (shell_decay hCb hZ ht))
    (fun K hK => by
      have h := hLS (K * K0) (by nlinarith)
      simp_rw [setLIntegral_comp_mul_pos _ hK0pos] at h
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine h.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
      field_simp)
  have hres : ∀ c, ∫⁻ r, F c r * ENNReal.ofReal (v r) =
      ∫⁻ t, ENNReal.ofReal K0 * F c (K0 * t) * ENNReal.ofReal (v (K0 * t)) := by
    intro c
    rw [lintegral_comp_mul_pos _ hK0pos, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp_rw [mul_assoc]
  simp_rw [hres]
  refine key.trans (ENNReal.ofReal_le_ofReal ?_)
  have := shell_numerics hCb hZ hLc hV
  rw [← hK0] at this
  calc _ = (Cb * (1 + |Real.log Z|) / (1 + Z) + 16 * (Cb * (1 / (K0 ^ 2 *
      Real.sqrt K0) + Z / K0 ^ 3))) * (Lc * K0 ^ 2) * (1 + V / K0 ^ 2) := by ring
    _ ≤ _ := this

end Thm102S

end Goldbach1745928.V7.Spectral
