import Goldbach1745928.V7.Lichtman.Lemma51Group
import Goldbach1745928.V7.Lichtman.Lemma51WeightSpec

/-!
# Lemma 5.1, step 6b: the `k ≠ 0` sum is a `quintSum` of Theorem 1.8
with `('C','D','N','R','S') = (4T_c/5, 4T_b/5, Y, R, 1/2)` (so `s = 1`).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real Goldbach1745928.V7.Spectral

noncomputable section

open scoped Classical

/-- Coefficients fed to Theorem 1.8 (`σ = ±1` selects `y = σ n`). -/
def bQ (B : ℤ × ℕ → ℂ) (σ : ℤ) (Y R : ℝ) (n r s : ℕ) : ℂ :=
  if s = 1 ∧ r ∈ dyadic R ∧ 1 ≤ n ∧ (n : ℝ) ≤ Y then B (σ * n, r) else 0

theorem dyadic_half : dyadic (1 / 2) = {1} := by
  unfold dyadic
  norm_num

theorem bQ_support (B : ℤ × ℕ → ℂ) (σ : ℤ) {Y R : ℝ} (hR : 0 ≤ R) :
    QuintSupport Y R (1 / 2) (bQ B σ Y R) := by
  intro n r s h
  unfold bQ at h
  split_ifs at h with hc
  · obtain ⟨rfl, hr, hn1, hnY⟩ := hc
    rw [mem_dyadic hR] at hr
    refine ⟨by omega, hnY, hr.1, hr.2, by norm_num, by norm_num⟩
  · exact absurd rfl h

theorem lWeight_eq_gbc {Tb Tc Y R : ℝ} (hY : 0 < Y) (hR : 0 < R) {c d n r : ℕ}
    (hn1 : 1 ≤ n) (hnY : (n : ℝ) ≤ Y) (hr1 : 1 ≤ r) (hr : (r : ℝ) ≤ 2 * R) :
    lWeight Tc Tb Y (2 * R) 1 ![(c : ℝ), d, n, r, 1] = (gbc Tb Tc d c : ℂ) := by
  unfold lWeight prodFun gbc
  simp only [Fin.prod_univ_five, wShape, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h1 : plat Y n = 1 := plat_eq_one hY (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    linarith) hnY
  have h2 : plat (2 * R) r = 1 := plat_eq_one (by positivity) (by
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    linarith) hr
  have h3 : plat 1 (1 : ℝ) = 1 := plat_eq_one one_pos (by norm_num) (by norm_num)
  rw [h1, h2, h3]
  push_cast
  ring

/-- **The `k ≠ 0` sum as a `quintSum`.** -/
theorem quintSum_eq (B : ℤ × ℕ → ℂ) (a σ : ℤ) {Tb Tc Y R : ℝ} (hY : 0 < Y) (hR : 0 < R) :
    quintSum (σ * a) 1 0 0 (4 / 5 * Tc) (4 / 5 * Tb) Y R (1 / 2) (bQ B σ Y R)
        (lWeight Tc Tb Y (2 * R) 1) =
      ∑ r ∈ dyadic R, ∑ n ∈ Icc 1 ⌊Y⌋₊, B (σ * n, r) * Vyz a Tb Tc (σ * n) r := by
  unfold quintSum
  rw [show Spectral.dyadic = dyadic from rfl, dyadic_half]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hr' := (mem_dyadic hR.le).mp hr
  have hr1 : 1 ≤ r := by
    have : (0 : ℝ) < r := by linarith [hr'.1]
    exact_mod_cast this
  rw [Finset.filter_singleton, if_pos (Nat.coprime_one_right r), Finset.sum_singleton]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn1 := (Finset.mem_Icc.mp hn).1
  have hnY : (n : ℝ) ≤ Y := (Nat.le_floor_iff hY.le).mp (Finset.mem_Icc.mp hn).2
  unfold bQ
  rw [if_pos ⟨rfl, hr, hn1, hnY⟩]
  congr 1
  unfold Vyz
  simp only [Nat.mod_one, true_and, one_mul, Nat.cast_one, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun c hc => ?_))
  split_ifs with h
  · rw [lWeight_eq_gbc hY hR hn1 hnY hr1 hr'.2]
    unfold eAdd
    congr 1
    unfold eC Spectral.invMod Lichtman.invMod
    congr 3
    push_cast; ring
  · rfl

end

end Goldbach1745928.V7.Lichtman
