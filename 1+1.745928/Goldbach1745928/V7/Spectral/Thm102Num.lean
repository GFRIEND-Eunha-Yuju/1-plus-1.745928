import Goldbach1745928.V7.Spectral.Thm102Sep
import Goldbach1745928.V7.Spectral.Thm102Reg

/-!
# Spectral layer, Theorem 10.2: numerics of the Bessel scale (owner: yuju)

`Zh a C M N R S ℓ` is the Bessel scale `Z₀ 2^ℓ` evaluated at `(r, s) = (R, S)`:
for `r ∼ R`, `s ∼ S`, `Zh/3 ≤ Z₀(r,s) 2^ℓ ≤ Zh` (`Z_bounds`), and
`(π²/2) W ≤ Zh² ≤ 8π² W` for `ℓ ≤ 2`, `W = |a|MN/(C²S²R)` (`Zh_sq`).
-/

noncomputable section

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- Bessel scale at `(r, s) = (R, S)`. -/
def Zh (a : ℤ) (C M N R S : ℝ) (ℓ : ℕ) : ℝ :=
  4 * Real.pi * Real.sqrt |(a : ℝ)| / (S * Real.sqrt R) * Real.sqrt (M * N / 2) / (4 * C) * 2 ^ ℓ

lemma Z0_eq (a : ℤ) (C M N : ℝ) (r s : ℕ) (R S : ℝ) (hR : 0 < R) (hS : 0 < S) (ℓ : ℕ) :
    Z0 a C M N r s * 2 ^ ℓ = Zh a C M N R S ℓ * (S * Real.sqrt R / (s * Real.sqrt r)) := by
  unfold Z0 Pk Zh
  have h1 : 0 < S * Real.sqrt R := by positivity
  field_simp

lemma Z_bounds {a : ℤ} {C M N R S : ℝ} (hR : 0 < R) (hS : 0 < S) (hZh : 0 ≤ Zh a C M N R S ℓ)
    {r s : ℕ} (hr1 : R < r) (hr2 : (r : ℝ) ≤ 2 * R) (hs1 : S < s) (hs2 : (s : ℝ) ≤ 2 * S) :
    Zh a C M N R S ℓ / 3 ≤ Z0 a C M N r s * 2 ^ ℓ ∧ Z0 a C M N r s * 2 ^ ℓ ≤ Zh a C M N R S ℓ := by
  rw [Z0_eq a C M N r s R S hR hS ℓ]
  have hsr : Real.sqrt R < Real.sqrt r := Real.sqrt_lt_sqrt hR.le hr1
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hr0 : 0 < (r : ℝ) := by linarith
  have hs0 : 0 < (s : ℝ) := by linarith
  have hsr2 : Real.sqrt r ≤ Real.sqrt 2 * Real.sqrt R := by
    rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt hr2
  have hs2' : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hden : 0 < s * Real.sqrt r := by positivity
  constructor
  · -- `S√R/(s√r) ≥ 1/(2√2) ≥ 1/3`
    have : (1 : ℝ) / 3 ≤ S * Real.sqrt R / (s * Real.sqrt r) := by
      rw [le_div_iff₀ hden]
      have : (s : ℝ) * Real.sqrt r ≤ 2 * S * (Real.sqrt 2 * Real.sqrt R) := by
        have := mul_le_mul hs2 hsr2 (Real.sqrt_nonneg _) (by linarith)
        linarith
      nlinarith [mul_pos hS hsR]
    calc Zh a C M N R S ℓ / 3 = Zh a C M N R S ℓ * (1 / 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this hZh
  · have : S * Real.sqrt R / (s * Real.sqrt r) ≤ 1 := by
      rw [div_le_one hden]
      exact (mul_lt_mul hs1 hsr.le hsR (by linarith)).le
    calc _ ≤ Zh a C M N R S ℓ * 1 := mul_le_mul_of_nonneg_left this hZh
      _ = _ := mul_one _

lemma Zh_nonneg (a : ℤ) {C M N R S : ℝ} (hC : 0 < C) (_hM : 0 ≤ M) (_hN : 0 ≤ N) (hR : 0 < R)
    (hS : 0 < S) (ℓ : ℕ) : 0 ≤ Zh a C M N R S ℓ := by
  unfold Zh; positivity

/-- `Zh² = (π²/2) 4^ℓ |a|MN/(C²S²R)`. -/
lemma Zh_sq (a : ℤ) {C M N R S : ℝ} (hC : 0 < C) (hM : 0 ≤ M) (hN : 0 ≤ N) (hR : 0 < R)
    (hS : 0 < S) (ℓ : ℕ) :
    Zh a C M N R S ℓ ^ 2 =
      Real.pi ^ 2 / 2 * 4 ^ ℓ * (|(a : ℝ)| * M * N / (C ^ 2 * S ^ 2 * R)) := by
  unfold Zh
  have h1 := Real.sq_sqrt (abs_nonneg (a : ℝ))
  have h2 := Real.sq_sqrt hR.le
  have h3 := Real.sq_sqrt (show 0 ≤ M * N / 2 by positivity)
  have h4 : ((2 : ℝ) ^ ℓ) ^ 2 = 4 ^ ℓ := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsR : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  calc (4 * Real.pi * Real.sqrt |(a : ℝ)| / (S * Real.sqrt R) * Real.sqrt (M * N / 2) /
        (4 * C) * 2 ^ ℓ) ^ 2
      = Real.pi ^ 2 * Real.sqrt |(a : ℝ)| ^ 2 * Real.sqrt (M * N / 2) ^ 2 * ((2 : ℝ) ^ ℓ) ^ 2 /
          (C ^ 2 * S ^ 2 * Real.sqrt R ^ 2) := by field_simp
    _ = _ := by rw [h1, h2, h3, h4]; field_simp

/-- `1/(1+Zh)² ≤ 1/(1+W)`. -/
lemma inv_one_add_Zh_sq (a : ℤ) {C M N R S : ℝ} (hC : 0 < C) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hR : 0 < R) (hS : 0 < S) (ℓ : ℕ) :
    1 / (1 + Zh a C M N R S ℓ) ^ 2 ≤ 1 / (1 + |(a : ℝ)| * M * N / (C ^ 2 * S ^ 2 * R)) := by
  have hZ := Zh_nonneg a hC hM hN hR hS ℓ
  have hsq := Zh_sq a hC hM hN hR hS ℓ
  set W := |(a : ℝ)| * M * N / (C ^ 2 * S ^ 2 * R)
  have hW : 0 ≤ W := by positivity
  have h4 : (1 : ℝ) ≤ 4 ^ ℓ := one_le_pow₀ (by norm_num)
  have hpi : (1 : ℝ) ≤ Real.pi ^ 2 / 2 := by nlinarith [Real.pi_gt_three]
  have : W ≤ Zh a C M N R S ℓ ^ 2 := by
    rw [hsq]
    have := mul_le_mul hpi h4 zero_le_one (by positivity)
    nlinarith
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

/-- `RS(1+Zh)² ≤ 160 (RS + |a|MN/(C²S))` for `ℓ ≤ 2`. -/
lemma RS_one_add_Zh_sq (a : ℤ) {C M N R S : ℝ} (hC : 0 < C) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hR : 0 < R) (hS : 0 < S) {ℓ : ℕ} (hℓ : ℓ ≤ 2) :
    R * S * (1 + Zh a C M N R S ℓ) ^ 2 ≤ 160 * (R * S + |(a : ℝ)| * M * N / (C ^ 2 * S)) := by
  have hsq := Zh_sq a hC hM hN hR hS ℓ
  set W := |(a : ℝ)| * M * N / (C ^ 2 * S ^ 2 * R)
  have hW : 0 ≤ W := by positivity
  have h4 : (4 : ℝ) ^ ℓ ≤ 16 := by
    calc (4 : ℝ) ^ ℓ ≤ 4 ^ 2 := pow_le_pow_right₀ (by norm_num) hℓ
      _ = 16 := by norm_num
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hZ2 : Zh a C M N R S ℓ ^ 2 ≤ 80 * W := by
    rw [hsq]
    have : Real.pi ^ 2 / 2 * 4 ^ ℓ ≤ 80 := by nlinarith [sq_nonneg Real.pi]
    nlinarith
  have hRW : R * S * W = |(a : ℝ)| * M * N / (C ^ 2 * S) := by
    simp only [W]; field_simp
  have : (1 + Zh a C M N R S ℓ) ^ 2 ≤ 2 + 2 * Zh a C M N R S ℓ ^ 2 := by
    nlinarith [sq_nonneg (1 - Zh a C M N R S ℓ)]
  have hRS : 0 < R * S := by positivity
  calc R * S * (1 + Zh a C M N R S ℓ) ^ 2 ≤ R * S * (2 + 2 * (80 * W)) := by
        apply mul_le_mul_of_nonneg_left _ hRS.le; linarith
    _ = 2 * (R * S) + 160 * (R * S * W) := by ring
    _ ≤ 160 * (R * S + |(a : ℝ)| * M * N / (C ^ 2 * S)) := by rw [hRW]; nlinarith

/-- `|log Z| ≤ |log Zh| + 2` for `Zh/3 ≤ Z ≤ Zh`. -/
lemma abs_log_le_of_scale {Z Zh : ℝ} (hZ : 0 < Z) (h1 : Zh / 3 ≤ Z) (h2 : Z ≤ Zh) :
    |Real.log Z| ≤ |Real.log Zh| + 2 := by
  have hZh : 0 < Zh := lt_of_lt_of_le hZ h2
  have hl1 : Real.log Z ≤ Real.log Zh := Real.log_le_log hZ h2
  have hl2 : Real.log Zh - Real.log 3 ≤ Real.log Z := by
    rw [← Real.log_div hZh.ne' (by norm_num)]; exact Real.log_le_log (by positivity) h1
  have h3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
  rw [abs_le]
  constructor <;> cases abs_cases (Real.log Zh) <;> linarith

/-- Majorant of `regBd` uniform in `(r, s)`. -/
lemma regBd_le {Cb Cε μ e M' ℓ Z Zh R S : ℝ} (hCb : 0 ≤ Cb) (hCε : 0 ≤ Cε) (hℓ : 0 ≤ ℓ)
    (hM' : 0 ≤ M') (hZ : 0 < Z) (h1 : Zh / 3 ≤ Z) (h2 : Z ≤ Zh) (hRS : 0 < R * S)
    (hμ0 : 0 ≤ μ) (hμ : μ ≤ 1 / (R * S)) :
    regBd Cb Z Cε μ e M' ℓ ≤ 64 * Cb * (3 + |Real.log Zh|) *
      ((R * S * (1 + Zh) ^ 2 + 3 * M' ^ (1 + e)) / (R * S * (1 + Zh))) * (Cε * ℓ) := by
  unfold regBd
  have hZh : 0 < Zh := lt_of_lt_of_le hZ h2
  have hlog := abs_log_le_of_scale hZ h1 h2
  have hp : 0 ≤ M' ^ (1 + e) := Real.rpow_nonneg hM' _
  have hA : 1 + Z + μ * M' ^ (1 + e) / (1 + Z) ≤
      (R * S * (1 + Zh) ^ 2 + 3 * M' ^ (1 + e)) / (R * S * (1 + Zh)) := by
    have e1 : (R * S * (1 + Zh) ^ 2 + 3 * M' ^ (1 + e)) / (R * S * (1 + Zh)) =
        (1 + Zh) + 3 * (1 / (R * S)) * M' ^ (1 + e) / (1 + Zh) := by
      have hR0 : R ≠ 0 := left_ne_zero_of_mul hRS.ne'
      have hS0 : S ≠ 0 := right_ne_zero_of_mul hRS.ne'
      field_simp
    rw [e1]
    have hinv : 1 / (1 + Z) ≤ 3 / (1 + Zh) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have : μ * M' ^ (1 + e) / (1 + Z) ≤ 3 * (1 / (R * S)) * M' ^ (1 + e) / (1 + Zh) := by
      calc μ * M' ^ (1 + e) / (1 + Z) = μ * M' ^ (1 + e) * (1 / (1 + Z)) := by ring
        _ ≤ (1 / (R * S)) * M' ^ (1 + e) * (3 / (1 + Zh)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hμ hp) hinv (by positivity) (by positivity)
        _ = _ := by ring
    linarith
  have hB : 0 ≤ 1 + Z + μ * M' ^ (1 + e) / (1 + Z) := by positivity
  calc 64 * Cb * (1 + |Real.log Z|) * (1 + Z + μ * M' ^ (1 + e) / (1 + Z)) * (Cε * ℓ)
      ≤ 64 * Cb * (3 + |Real.log Zh|) *
          ((R * S * (1 + Zh) ^ 2 + 3 * M' ^ (1 + e)) / (R * S * (1 + Zh))) * (Cε * ℓ) := by
        have h64 : 0 ≤ 64 * Cb := by positivity
        have hlg : 1 + |Real.log Z| ≤ 3 + |Real.log Zh| := by linarith
        have hCl : 0 ≤ Cε * ℓ := by positivity
        have := mul_le_mul (mul_le_mul_of_nonneg_left hlg h64) hA hB (by positivity)
        exact mul_le_mul_of_nonneg_right this hCl

-- PLACEHOLDER_NUM

end Thm102S

end Goldbach1745928.V7.Spectral
