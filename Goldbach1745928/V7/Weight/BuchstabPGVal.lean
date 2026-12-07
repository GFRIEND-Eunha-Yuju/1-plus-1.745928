import Goldbach1745928.V7.Weight.BuchstabPGSound

/-!
# Rational cell value ≤ real cell value (eunha2, pair gain)

`gtLo`/`gtUp` are sound for `G` on `t ≤ 4`, hence `valq ≤ val` under `pgExtraOk`.
-/

namespace Goldbach1745928.V7.Weight

open Real

theorem gt_node {t : ℚ} (h2 : ¬ t ≤ 2) (h4 : t ≤ 4) :
    let k := (⌊(t - 2) * 100⌋).toNat
    k ≤ 200 ∧ (2 + (k : ℝ) / 100) ≤ t ∧ (t : ℝ) ≤ 2 + ((k + 1 : ℕ) : ℝ) / 100 := by
  intro k
  have hpos : 0 ≤ ⌊(t - 2) * 100⌋ := Int.floor_nonneg.2 (by push Not at h2; nlinarith)
  have hk : (k : ℤ) = ⌊(t - 2) * 100⌋ := Int.toNat_of_nonneg hpos
  have hf1 := Int.floor_le ((t - 2) * 100)
  have hf2 := Int.lt_floor_add_one ((t - 2) * 100)
  rw [← hk] at hf1 hf2
  have hkq : ((k : ℤ) : ℚ) = (k : ℚ) := by norm_cast
  rw [hkq] at hf1 hf2
  refine ⟨?_, ?_, ?_⟩
  · have : (k : ℚ) < 201 := by nlinarith
    exact_mod_cast (show (k : ℚ) ≤ 200 by
      have : (k : ℚ) < 201 := this
      have h' : k < 201 := by exact_mod_cast this
      exact_mod_cast (Nat.lt_succ_iff.mp h'))
  · have : (2 : ℚ) + k / 100 ≤ t := by linarith
    have h' : (((2 : ℚ) + k / 100 : ℚ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast this
    push_cast at h'; exact h'
  · have : t ≤ (2 : ℚ) + ((k + 1 : ℕ) : ℚ) / 100 := by push_cast; linarith
    have h' : (t : ℝ) ≤ (((2 : ℚ) + ((k + 1 : ℕ) : ℚ) / 100 : ℚ) : ℝ) := by exact_mod_cast this
    push_cast at h' ⊢; exact h'

theorem gtLo_le {t : ℚ} (h4 : t ≤ 4) : (gtLo t : ℝ) ≤ pgG t := by
  unfold gtLo
  split_ifs with h2
  · simp only [Rat.cast_zero]; exact pgG_nonneg' _
  · obtain ⟨hk, hn, -⟩ := gt_node h2 h4
    set k := (⌊(t - 2) * 100⌋).toNat
    have hT := (pgTab hk).1
    have hF := (tabF_sound (k := k) (by omega)).1
    have hP := (pgG_point_bounds hn le_rfl).1
    push_cast
    have : ((t : ℝ) - (2 + (k : ℝ) / 100)) * tabFLo k ≤
        ((t : ℝ) - (2 + (k : ℝ) / 100)) * profileLower (2 + (k : ℝ) / 100) :=
      mul_le_mul_of_nonneg_left hF (by linarith)
    linarith

theorem le_gtUp {t : ℚ} (h4 : t ≤ 4) : pgG t ≤ (gtUp t : ℝ) := by
  unfold gtUp
  split_ifs with h2
  · simp only [Rat.cast_zero]; rw [pgG_eq_zero (by exact_mod_cast h2)]
  · obtain ⟨hk, hn, hm⟩ := gt_node h2 h4
    set k := (⌊(t - 2) * 100⌋).toNat
    have hT := (pgTab hk).2
    have hF := (tabF_sound (k := k + 1) (by omega)).2
    have hP := (pgG_point_bounds hn hm).2
    push_cast at hF hP ⊢
    have : ((t : ℝ) - (2 + (k : ℝ) / 100)) * profileLower (2 + ((k : ℝ) + 1) / 100) ≤
        ((t : ℝ) - (2 + (k : ℝ) / 100)) * tabFUp (k + 1) :=
      mul_le_mul_of_nonneg_left hF (by linarith)
    linarith

end Goldbach1745928.V7.Weight

namespace Goldbach1745928.V7.Weight

theorem valq_le_val (c : PGQ) (x0 x1 y0 y1 u0 u1 : ℚ) (hcP : 0 ≤ c.cP) (hcN : 0 ≤ c.cN)
    (hq : (c.q0 + c.qx * ((x0 + x1) / 2) + c.qy * ((y0 + y1) / 2)) / ((u0 + u1) / 2) - 2 ≤ 4)
    (t1 : c.tq x0 y0 u0 ≤ 4) (t2 : c.tq x0 y0 u1 ≤ 4) (t3 : c.tq x0 y1 u0 ≤ 4)
    (t4 : c.tq x0 y1 u1 ≤ 4) (t5 : c.tq x1 y0 u0 ≤ 4) (t6 : c.tq x1 y0 u1 ≤ 4)
    (t7 : c.tq x1 y1 u0 ≤ 4) (t8 : c.tq x1 y1 u1 ≤ 4) :
    ((c.valq u0 u1 y0 y1 x0 x1 : ℚ) : ℝ) ≤ c.toPGL.val u0 u1 y0 y1 x0 x1 := by
  have hP := gtLo_le hq
  have g1 := le_gtUp t1; have g2 := le_gtUp t2; have g3 := le_gtUp t3; have g4 := le_gtUp t4
  have g5 := le_gtUp t5; have g6 := le_gtUp t6; have g7 := le_gtUp t7; have g8 := le_gtUp t8
  push_cast at hP
  have hcP' : (0 : ℝ) ≤ c.cP := by exact_mod_cast hcP
  have hcN' : (0 : ℝ) ≤ c.cN := by exact_mod_cast hcN
  unfold PGQ.valq PGL.val
  simp only [PGQ.toPGL, PGL.N, PGL.Q, PGL.R, PGQ.tq, PGQ.Rq]
  push_cast
  have := mul_le_mul_of_nonneg_left hP hcP'
  have := mul_le_mul_of_nonneg_left (by linarith [g1, g2, g3, g4, g5, g6, g7, g8] :
    pgG ((c.tq x0 y0 u0 : ℚ) : ℝ) + pgG ((c.tq x0 y0 u1 : ℚ) : ℝ) + (pgG ((c.tq x0 y1 u0 : ℚ) : ℝ) + pgG ((c.tq x0 y1 u1 : ℚ) : ℝ)) +
      (pgG ((c.tq x1 y0 u0 : ℚ) : ℝ) + pgG ((c.tq x1 y0 u1 : ℚ) : ℝ) + (pgG ((c.tq x1 y1 u0 : ℚ) : ℝ) + pgG ((c.tq x1 y1 u1 : ℚ) : ℝ))) ≤
    ((gtUp (c.tq x0 y0 u0) : ℝ) + gtUp (c.tq x0 y0 u1) + (gtUp (c.tq x0 y1 u0) + gtUp (c.tq x0 y1 u1)) +
      (gtUp (c.tq x1 y0 u0) + gtUp (c.tq x1 y0 u1) + (gtUp (c.tq x1 y1 u0) + gtUp (c.tq x1 y1 u1)))))
    hcN'
  simp only [PGQ.tq, PGQ.Rq] at this
  push_cast at this
  linarith

end Goldbach1745928.V7.Weight
