import Goldbach1745928.V7.Spectral.LargeSieveHT
import Goldbach1745928.V7.Spectral.LargeSieveHRat

/-!
# L6 leaf: bounds for `φ = P·tanh(πt)` and `ψ = Q·tanh(πt)` and their derivatives (spec1)

`φ(t) = t (t²+1/4)/(t²+4) tanh(πt)` (the K-free factor of `h_K(t) t tanh(πt)`), `ψ = tφ`.
-/

open Real

namespace Goldbach1745928.V7.Spectral.L6

private lemma pi4 : π ≤ 4 := Real.pi_le_four

private lemma base (t : ℝ) : |tT t| ≤ 1 ∧ 0 ≤ tS t ∧ tS t ≤ 1 ∧ 0 ≤ |t| :=
  ⟨abs_tT_le t, tS_nonneg t, tS_le_one t, abs_nonneg t⟩

lemma phi0_le (t : ℝ) : |qD0 rP0 t| ≤ 1 + |t| := by
  obtain ⟨hT, -, -, -⟩ := base t
  unfold qD0; rw [abs_mul]
  calc |rP0 t| * |tT t| ≤ (1 + |t|) * 1 :=
        mul_le_mul (rP0_le t) hT (abs_nonneg _) (by positivity)
    _ = 1 + |t| := mul_one _

lemma phi1_le (t : ℝ) : |qD1 rP0 rP1 t| ≤ 21 := by
  obtain ⟨hT, hS0, hS1, ha⟩ := base t
  unfold qD1
  have e1 : |rP1 t * tT t| ≤ 4 := by
    rw [abs_mul]; nlinarith [rP1_le t, abs_nonneg (rP1 t), abs_nonneg (tT t)]
  have e2 : |π * rP0 t * tS t| ≤ 16 := by
    rw [abs_mul, abs_mul, abs_of_pos pi_pos, abs_of_nonneg hS0]
    have w := tS_le_inv t (k := 0) (by norm_num)
    have w1 := tS_le_inv t (k := 1) (by norm_num)
    rw [pow_one] at w1
    have : (1 + |t|) * tS t ≤ 4 := w1.trans (div_le_self (by norm_num) (by nlinarith [sq_nonneg t]))
    have h := mul_le_mul_of_nonneg_right (rP0_le t) hS0
    have : |rP0 t| * tS t ≤ 4 := by linarith
    nlinarith [pi4, pi_pos, abs_nonneg (rP0 t)]
  exact (abs_add_le _ _).trans (by linarith)

lemma phi2_le (t : ℝ) : |qD2 rP0 rP1 rP2 t| ≤ 800 / (1 + t ^ 2) := by
  obtain ⟨hT, hS0, hS1, ha⟩ := base t
  have hw := (rw0_facts t).1
  have i0 := tS_le_inv t (k := 0) (by norm_num)
  have i1 := tS_le_inv t (k := 1) (by norm_num)
  simp only [pow_zero, one_mul, pow_one] at i0 i1
  set d := 4 / (1 + t ^ 2)
  have hd : 1 / (1 + t ^ 2) = d / 4 := by simp only [d]; ring
  unfold qD2
  have e1 : |rP2 t * tT t| ≤ 14 * (d / 4) := by
    rw [abs_mul, ← hd]
    calc |rP2 t| * |tT t| ≤ 14 * rw0 t * 1 :=
          mul_le_mul (rP2_le t) hT (abs_nonneg _) (by have := rw0_pos t; positivity)
      _ ≤ 14 * (1 / (1 + t ^ 2)) := by linarith
  have e2 : |2 * π * rP1 t * tS t| ≤ 32 * d := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos pi_pos, abs_of_nonneg hS0]
    have := rP1_le t
    have := abs_nonneg (rP1 t)
    have k : |rP1 t| * tS t ≤ 4 * d := mul_le_mul (rP1_le t) i0 hS0 (by norm_num)
    have hk0 : 0 ≤ |rP1 t| * tS t := by positivity
    calc |2| * π * |rP1 t| * tS t = 2 * π * (|rP1 t| * tS t) := by norm_num; ring
      _ ≤ 2 * 4 * (4 * d) := by gcongr; exact pi4
      _ = 32 * d := by ring
  have e3 : |2 * π ^ 2 * rP0 t * tT t * tS t| ≤ 32 * 4 * d := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hS0, abs_of_pos (by positivity : 0 < π ^ 2)]
    have h0 := rP0_le t
    have k : |rP0 t| * |tT t| * tS t ≤ d := by
      have := mul_le_mul h0 hT (abs_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_right this hS0
      nlinarith
    have hp : π ^ 2 ≤ 16 := by nlinarith [pi4, pi_pos]
    have hk0 : 0 ≤ |rP0 t| * |tT t| * tS t := by positivity
    calc |2| * π ^ 2 * |rP0 t| * |tT t| * tS t = 2 * π ^ 2 * (|rP0 t| * |tT t| * tS t) := by
          norm_num; ring
      _ ≤ 2 * 16 * d := by gcongr
      _ ≤ 32 * 4 * d := by nlinarith [show 0 ≤ d by positivity]
  have := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)
  have hd0 : 0 ≤ d := by positivity
  calc _ ≤ 14 * (d / 4) + 32 * d + 32 * 4 * d := this
    _ ≤ 200 * d := by linarith
    _ = 800 / (1 + t ^ 2) := by simp only [d]; ring

lemma tm3 (c x y : ℝ) {X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |c * x * y| ≤ |c| * X * Y := by
  rw [abs_mul, abs_mul]
  have := (abs_nonneg x).trans hx
  have := abs_nonneg c
  gcongr

lemma tm4 (c x y z : ℝ) {X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) :
    |c * x * y * z| ≤ |c| * X * Y * Z := by
  rw [abs_mul]
  have := (abs_nonneg z).trans hz
  have := tm3 c x y hx hy
  have h0 : 0 ≤ |c| * X * Y := (abs_nonneg _).trans this
  calc |c * x * y| * |z| ≤ (|c| * X * Y) * Z := mul_le_mul this hz (abs_nonneg _) h0
    _ = _ := rfl

/-- `(t² + 8) S ≤ 32/(1+t²)` and `(1+|t|) S ≤ 4/(1+t²)`, `S ≤ 4/(1+t²)`. -/
lemma tS_facts (t : ℝ) : (t ^ 2 + 8) * tS t ≤ 32 / (1 + t ^ 2) ∧
    (2 * |t| + 2) * tS t ≤ 8 / (1 + t ^ 2) ∧ tS t ≤ 4 / (1 + t ^ 2) := by
  have i0 := tS_le_inv t (k := 0) (by norm_num)
  have i1 := tS_le_inv t (k := 1) (by norm_num)
  have i2 := tS_le_inv t (k := 2) (by norm_num)
  simp only [pow_zero, one_mul, pow_one] at i0 i1
  have hS := tS_nonneg t
  have ha := abs_nonneg t
  refine ⟨?_, ?_, i0⟩
  · have : t ^ 2 + 8 ≤ 8 * (1 + |t|) ^ 2 := by nlinarith [sq_abs t]
    calc (t ^ 2 + 8) * tS t ≤ 8 * (1 + |t|) ^ 2 * tS t := by gcongr
      _ ≤ 8 * (4 / (1 + t ^ 2)) := by rw [mul_assoc]; gcongr
      _ = 32 / (1 + t ^ 2) := by ring
  · calc (2 * |t| + 2) * tS t = 2 * ((1 + |t|) * tS t) := by ring
      _ ≤ 2 * (4 / (1 + t ^ 2)) := by gcongr
      _ = 8 / (1 + t ^ 2) := by ring

lemma inv_le_one' (t : ℝ) {c : ℝ} (hc : 0 ≤ c) : c / (1 + t ^ 2) ≤ c :=
  div_le_self hc (by nlinarith [sq_nonneg t])

lemma psi0_le (t : ℝ) : |qD0 rQ0 t| ≤ t ^ 2 + 8 := by
  unfold qD0; rw [abs_mul]
  calc |rQ0 t| * |tT t| ≤ (t ^ 2 + 8) * 1 :=
        mul_le_mul (rQ0_le t) (abs_tT_le t) (abs_nonneg _) (by positivity)
    _ = _ := mul_one _

lemma psi1_le (t : ℝ) : |qD1 rQ0 rQ1 t| ≤ 2 * |t| + 130 := by
  obtain ⟨f1, -, -⟩ := tS_facts t
  have hS := tS_nonneg t
  unfold qD1
  have e1 : |rQ1 t * tT t| ≤ 2 * |t| + 2 := by
    rw [abs_mul]
    calc |rQ1 t| * |tT t| ≤ (2 * |t| + 2) * 1 :=
          mul_le_mul (rQ1_le t) (abs_tT_le t) (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have e2 : |π * rQ0 t * tS t| ≤ 128 := by
    have := tm3 π (rQ0 t) (tS t) (rQ0_le t) (le_of_eq (abs_of_nonneg hS))
    rw [abs_of_pos pi_pos] at this
    have k := f1.trans (inv_le_one' t (by norm_num))
    calc _ ≤ π * (t ^ 2 + 8) * tS t := this
      _ = π * ((t ^ 2 + 8) * tS t) := by ring
      _ ≤ 4 * 32 := by gcongr; exact pi4
      _ = 128 := by norm_num
  exact (abs_add_le _ _).trans (by linarith)

private lemma sS (t : ℝ) : |tS t| ≤ tS t := le_of_eq (abs_of_nonneg (tS_nonneg t))

private lemma pc (k : ℕ) : |π ^ k| ≤ 4 ^ k := by
  rw [abs_of_pos (pow_pos pi_pos k)]; exact pow_le_pow_left₀ pi_pos.le pi4 k

lemma psi2_le (t : ℝ) : |qD2 rQ0 rQ1 rQ2 t| ≤ 1100 := by
  obtain ⟨f1, f2, -⟩ := tS_facts t
  have g1 := f1.trans (inv_le_one' t (by norm_num))
  have g2 := f2.trans (inv_le_one' t (by norm_num))
  have hS := tS_nonneg t
  unfold qD2
  have e1 : |rQ2 t * tT t| ≤ 12 := by
    rw [abs_mul]; nlinarith [rQ2_le t, abs_tT_le t, abs_nonneg (rQ2 t), abs_nonneg (tT t)]
  have e2 : |2 * π * rQ1 t * tS t| ≤ 64 := by
    have := tm3 (2 * π) (rQ1 t) (tS t) (rQ1_le t) (sS t)
    have hc : |2 * π| ≤ 8 := by rw [abs_of_pos (by positivity)]; linarith [pi4]
    calc _ ≤ |2 * π| * (2 * |t| + 2) * tS t := this
      _ = |2 * π| * ((2 * |t| + 2) * tS t) := by ring
      _ ≤ 8 * 8 := by gcongr
      _ = 64 := by norm_num
  have e3 : |2 * π ^ 2 * rQ0 t * tT t * tS t| ≤ 1024 := by
    have := tm4 (2 * π ^ 2) (rQ0 t) (tT t) (tS t) (rQ0_le t) (abs_tT_le t) (sS t)
    have hc : |2 * π ^ 2| ≤ 32 := by
      rw [abs_mul, abs_two]; have := pc 2; norm_num at this ⊢; linarith
    calc _ ≤ |2 * π ^ 2| * (t ^ 2 + 8) * 1 * tS t := this
      _ = |2 * π ^ 2| * ((t ^ 2 + 8) * tS t) := by ring
      _ ≤ 32 * 32 := by gcongr
      _ = 1024 := by norm_num
  have := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)
  linarith

lemma psi3_le (t : ℝ) : |qD3 rQ0 rQ1 rQ2 rQ3 t| ≤ 14000 / (1 + t ^ 2) := by
  obtain ⟨f1, f2, f0⟩ := tS_facts t
  have hS := tS_nonneg t
  have hS1 := tS_le_one t
  set d := 1 / (1 + t ^ 2) with hd
  have hd0 : 0 ≤ d := by positivity
  have r1 : 32 / (1 + t ^ 2) = 32 * d := by rw [hd]; ring
  have r2 : 8 / (1 + t ^ 2) = 8 * d := by rw [hd]; ring
  have r0 : 4 / (1 + t ^ 2) = 4 * d := by rw [hd]; ring
  rw [r1] at f1; rw [r2] at f2; rw [r0] at f0
  unfold qD3
  have e1 : |rQ3 t * tT t| ≤ 68 * d := by
    rw [abs_mul]
    have hw := (rw0_facts t).1
    have := mul_le_mul (rQ3_le t) (abs_tT_le t) (abs_nonneg _) (by have := rw0_pos t; positivity)
    nlinarith
  have e2 : |3 * π * rQ2 t * tS t| ≤ 576 * d := by
    have := tm3 (3 * π) (rQ2 t) (tS t) (rQ2_le t) (sS t)
    have hc : |3 * π| ≤ 12 := by rw [abs_of_pos (by positivity)]; linarith [pi4]
    calc _ ≤ |3 * π| * 12 * tS t := this
      _ ≤ 12 * 12 * (4 * d) := by gcongr
      _ = 576 * d := by ring
  have e3 : |6 * π ^ 2 * rQ1 t * tT t * tS t| ≤ 768 * d := by
    have := tm4 (6 * π ^ 2) (rQ1 t) (tT t) (tS t) (rQ1_le t) (abs_tT_le t) (sS t)
    have hc : |6 * π ^ 2| ≤ 96 := by
      rw [abs_mul]; have := pc 2; norm_num at this ⊢; linarith
    calc _ ≤ |6 * π ^ 2| * (2 * |t| + 2) * 1 * tS t := this
      _ = |6 * π ^ 2| * ((2 * |t| + 2) * tS t) := by ring
      _ ≤ 96 * (8 * d) := by gcongr
      _ = 768 * d := by ring
  have e4 : |2 * π ^ 3 * rQ0 t * tS t ^ 2| ≤ 4096 * d := by
    have hs2 : |tS t ^ 2| ≤ tS t := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    have := tm3 (2 * π ^ 3) (rQ0 t) (tS t ^ 2) (rQ0_le t) hs2
    have hc : |2 * π ^ 3| ≤ 128 := by
      rw [abs_mul, abs_two]; have := pc 3; norm_num at this ⊢; linarith
    calc _ ≤ |2 * π ^ 3| * (t ^ 2 + 8) * tS t := this
      _ = |2 * π ^ 3| * ((t ^ 2 + 8) * tS t) := by ring
      _ ≤ 128 * (32 * d) := by gcongr
      _ = 4096 * d := by ring
  have e5 : |4 * π ^ 3 * rQ0 t * tT t ^ 2 * tS t| ≤ 8192 * d := by
    have hT2 : |tT t ^ 2| ≤ 1 := by
      rw [abs_pow]; have := abs_tT_le t
      exact pow_le_one₀ (abs_nonneg _) this
    have := tm4 (4 * π ^ 3) (rQ0 t) (tT t ^ 2) (tS t) (rQ0_le t) hT2 (sS t)
    have hc : |4 * π ^ 3| ≤ 256 := by
      rw [abs_mul]; have := pc 3; norm_num at this ⊢; linarith
    calc _ ≤ |4 * π ^ 3| * (t ^ 2 + 8) * 1 * tS t := this
      _ = |4 * π ^ 3| * ((t ^ 2 + 8) * tS t) := by ring
      _ ≤ 256 * (32 * d) := by gcongr
      _ = 8192 * d := by ring
  have := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
    ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add e1 e2)) e3)) e4)) e5)
  calc _ ≤ 68 * d + 576 * d + 768 * d + 4096 * d + 8192 * d := this
    _ ≤ 14000 * d := by linarith
    _ = 14000 / (1 + t ^ 2) := by rw [hd]; ring

end Goldbach1745928.V7.Spectral.L6
