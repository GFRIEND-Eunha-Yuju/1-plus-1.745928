import Goldbach1745928.V7.Spectral.ExceptionalSplit
import Goldbach1745928.V7.Spectral.ExceptionalAvg

/-!
# One level of (9.18): exceptional terms bounded by the Kloosterman side (owner: spec2)

`∑_j Y^{2t_j} |∑ b_n ρ_{j∞}(n)|² ≤ (‖G‖ + R)/c` when `c Y^{2t} ≤ sgn φ̂(it)` and the
Kuznetsov identity has Kloosterman side `G`.
-/

noncomputable section

open Complex Finset ComplexConjugate MeasureTheory
open scoped Classical

namespace Goldbach1745928.V7.Spectral

theorem level_lower {q : ℕ} (D : SpectralData q) (hKS : ∀ j, (D.κ j).im ≤ 7 / 64)
    (T : BesselTransforms) {N Y c sgn : ℝ} (b : ℕ → ℂ) (φ : ℝ → ℂ) (hY : 0 < Y) (hc : 0 < c)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hlow : ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
      (T.hat φ (t * I)).im = 0 ∧ c * Y ^ (2 * t) ≤ sgn * (T.hat φ (t * I)).re)
    (sM : Summable (maassB D T 1 N b φ)) (hsum : Summable (excTerm D Y N b))
    {Rm Rr : ℝ}
    (hreg : ∀ F : Finset D.MaassIdx, ∑ j ∈ F.filter (fun j => ¬ D.IsExceptional j),
      ‖maassB D T 1 N b φ j‖ ≤ Rm)
    {H G : ℂ} (hH : ‖H‖ ≤ Rr) (hid : H + ∑' j, maassB D T 1 N b φ j = G) :
    ∑' j, excTerm D Y N b j ≤ (sgn * G.re + Rr + Rm) / c := by
  have hexc : ∀ j, D.IsExceptional j →
      0 ≤ sgn * (maassB D T 1 N b φ j).re ∧
      c * excTerm D Y N b j ≤ sgn * (maassB D T 1 N b φ j).re := by
    intro j hj
    obtain ⟨e, ht0, ht, _, hcosh, hc0, hc1⟩ := exc_facts D hKS j hj
    set t := (D.κ j).im
    obtain ⟨him, hlo⟩ := hlow t ht0 (by linarith)
    set L2 := ‖linF N b (fun n => D.ρ j 1 n)‖ ^ 2
    have hL2 : 0 ≤ L2 := by positivity
    have hre : sgn * (maassB D T 1 N b φ j).re =
        L2 * (sgn * (T.hat φ (t * I)).re) / Real.cos (Real.pi * t) := by
      simp only [maassB]
      rw [hcosh, e]
      have hh : T.hat φ (t * I) = (((T.hat φ (t * I)).re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [him])
      rw [hh, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
      simp only [Complex.ofReal_re, L2]
      ring
    have hYt : 0 < Y ^ (2 * t) := Real.rpow_pos_of_pos hY _
    have hpos : L2 * (c * Y ^ (2 * t)) ≤ sgn * (maassB D T 1 N b φ j).re := by
      rw [hre, le_div_iff₀ hc0]
      calc L2 * (c * Y ^ (2 * t)) * Real.cos (Real.pi * t) ≤ L2 * (c * Y ^ (2 * t)) := by
            have : 0 ≤ L2 * (c * Y ^ (2 * t)) := by positivity
            nlinarith
        _ ≤ L2 * (sgn * (T.hat φ (t * I)).re) := mul_le_mul_of_nonneg_left hlo hL2
    refine ⟨le_trans (by positivity) hpos, ?_⟩
    have : excTerm D Y N b j = Y ^ (2 * t) * L2 := by
      unfold excTerm; rw [if_pos hj]; rfl
    rw [this]
    calc c * (Y ^ (2 * t) * L2) = L2 * (c * Y ^ (2 * t)) := by ring
      _ ≤ _ := hpos
  refine hsum.tsum_le_of_sum_le fun F => ?_
  have hlow' := spec_lower_re sM (fun j => D.IsExceptional j) hsgn (fun j hj => (hexc j hj).1)
    hreg hH hid F
  rw [← Finset.sum_filter_add_sum_filter_not F (fun j => D.IsExceptional j)]
  have h0 : ∑ j ∈ F.filter (fun j => ¬ D.IsExceptional j), excTerm D Y N b j = 0 :=
    Finset.sum_eq_zero fun j hj => by
      unfold excTerm; rw [if_neg (Finset.mem_filter.mp hj).2]
  rw [h0, add_zero, le_div_iff₀ hc, Finset.sum_mul]
  refine le_trans ?_ hlow'
  refine Finset.sum_le_sum fun j hj => ?_
  rw [mul_comm]
  exact (hexc j (Finset.mem_filter.mp hj).2).2

end Goldbach1745928.V7.Spectral
