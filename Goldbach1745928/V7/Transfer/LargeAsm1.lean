import Goldbach1745928.V7.Transfer.LargePP

/-!
# V7 §3.7–§3.9: assembling the large-slot reductions

* `Box.trim`: shrinking `hi_i` to (largest prime of slot `i`) `+ 1` keeps the tuples.
* `trueDisc_congr`: `trueDisc` depends on the box only through its tuples.
* `assemble1/2`: Abel summation and `thetaAF ↦ lamAF` in every slot, reducing
  `wErr` of the slot products to the rough-`Λ` core plus prime-power errors.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction

theorem trueDisc_congr {k : ℕ} {N Q : ℕ} {b b' : Box k} (h : b.tuples = b'.tuples)
    (c : ℕ → ℝ) : trueDisc N Q b c = trueDisc N Q b' c := by
  unfold trueDisc boxCount boxCop
  rw [h]

theorem trueDisc_of_empty {k : ℕ} {N Q : ℕ} (b : Box k) (c : ℕ → ℝ) (h : b.tuples = ∅) :
    trueDisc N Q b c = 0 := by
  unfold trueDisc
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [boxTerm_eq b (by simp [h]) d, h, Finset.sum_empty, mul_zero]

/-- Trimming the slots to their largest primes. -/
theorem Box.trim {k : ℕ} (b : Box k) (hne : b.tuples.Nonempty) :
    ∃ b' : Box k, b'.lo = b.lo ∧ b'.tuples = b.tuples ∧ (∀ i, b'.hi i ≤ b.hi i) ∧
      (fun i => b'.hi i - 1) ∈ b.tuples ∧ ∀ i, b'.lo i < b'.hi i := by
  obtain ⟨p, hp⟩ := hne
  have hs : ∀ i, (b.slot i).Nonempty := fun i => ⟨p i, by
    have := Box.mem_tuples hp i
    simp only [Box.slot, Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩⟩
  set m : Fin k → ℕ := fun i => (b.slot i).max' (hs i) with hm
  have hmem : ∀ i, b.lo i ≤ m i ∧ m i < b.hi i ∧ (m i).Prime := fun i => by
    have := (b.slot i).max'_mem (hs i)
    simp only [Box.slot, Finset.mem_filter, Finset.mem_Ico] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have hmax : ∀ i, ∀ n ∈ b.slot i, n ≤ m i := fun i n hn => (b.slot i).le_max' n hn
  refine ⟨⟨b.lo, fun i => m i + 1⟩, rfl, ?_, fun i => (hmem i).2.1, ?_,
    fun i => Nat.lt_succ_of_le (hmem i).1⟩
  · unfold Box.tuples
    congr 1
    funext i
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, by have := (hmem i).2.1; omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      have := hmax i n (by simp only [Box.slot, Finset.mem_filter, Finset.mem_Ico]; tauto)
      exact ⟨⟨h1, by omega⟩, h3⟩
  · simp only [Box.tuples, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_Ico,
      Nat.add_sub_cancel]
    exact fun i => ⟨⟨(hmem i).1, (hmem i).2.1⟩, (hmem i).2.2⟩

theorem thetaAF_supp {lo t m : ℕ} (h : thetaAF lo t m ≠ 0) : m ∈ Ico lo t := by
  rw [thetaAF_apply] at h
  split_ifs at h with hc
  · exact Finset.mem_Ico.mpr ⟨hc.1, hc.2.1⟩
  · exact absurd rfl h

theorem thetaAF_abs_le (lo t m : ℕ) : |thetaAF lo t m| ≤ Real.log t := by
  rw [thetaAF_apply]
  split_ifs with hc
  · rw [abs_of_nonneg (Real.log_natCast_nonneg m)]
    exact Real.log_le_log (by exact_mod_cast hc.2.2.pos) (by exact_mod_cast hc.2.1.le)
  · rw [abs_zero]; exact Real.log_natCast_nonneg t

theorem lamAF_supp {z : ℝ} {lo t m : ℕ} (h : lamAF z lo t m ≠ 0) : m ∈ Ico lo t := by
  rw [lamAF_apply] at h
  split_ifs at h with hc
  · exact Finset.mem_Ico.mpr hc
  · exact absurd rfl h
  · exact absurd rfl h

theorem lamAF_abs_le (z : ℝ) (lo t m : ℕ) : |lamAF z lo t m| ≤ Real.log t := by
  rw [lamAF_apply]
  split_ifs with hc hr
  · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp [Real.log_natCast_nonneg]
    · exact ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hc.2.le))
  · rw [abs_zero]; exact Real.log_natCast_nonneg t
  · rw [abs_zero]; exact Real.log_natCast_nonneg t

theorem abs_three_le {x y w : ℝ} : |x| ≤ |x - y| + |y - w| + |w| := by
  calc |x| = |(x - y) + (y - w) + w| := by ring_nf
    _ ≤ _ := abs_add_three _ _ _

/-- **Rank one**: Abel summation, then prime powers removed. -/
theorem assemble1 {N Q : ℕ} {c : ℕ → ℝ} {Cc E0 R z : ℝ} {lo hi : ℕ} (hN : 1 ≤ N)
    (hQ : Q ≤ N) (hc : ∀ d, |c d| ≤ Cc) (hz : z < lo) (hlo : 2 ≤ lo)
    (hlog : 1 ≤ Real.log lo) (hle : lo ≤ hi) (hE0 : 0 ≤ E0) (hR : 0 ≤ R)
    (hcore : ∀ t, lo ≤ t → t ≤ hi → |wErr N Q c (lamAF z lo t)| ≤ E0)
    (hRt : ∀ t, lo ≤ t → t ≤ hi → Cc * (Real.log t * 1) * Real.sqrt
      (((Nat.sqrt t * Nat.log 2 t : ℝ) * 1) *
        (12 * N * (1 + Real.log (2 * N)) ^ ExceptionalValues.exceptionalExponent 2 1)) ≤ R) :
    |wErr N Q c (slotAF lo hi)| ≤ E0 + R := by
  have hθ : ∀ t, lo ≤ t → t ≤ hi → |wErr N Q c (thetaAF lo t * 1)| ≤ E0 + R := by
    intro t h1 h2
    have a := wErr_theta_lam (L := 1) (lo := lo) (t := t) hN hQ hc hz (1 : ArithmeticFunction ℝ) {1}
      (fun m hm => by
        rw [ArithmeticFunction.one_apply] at hm
        split_ifs at hm with h; · simp [h]
        exact absurd rfl hm)
      (fun m => by
        rw [ArithmeticFunction.one_apply]; split_ifs <;> simp)
    rw [Finset.card_singleton, Nat.cast_one, mul_one (lamAF z lo t)] at a
    have b := hcore t h1 h2
    have r := hRt t h1 h2
    have := abs_sub_abs_le_abs_sub (wErr N Q c (thetaAF lo t * 1)) (wErr N Q c (lamAF z lo t))
    linarith
  have h := abel_wErr N Q c 1 hlo hle hθ
  rw [mul_one] at h
  exact h.trans (div_le_self (by linarith) hlog)

/-- **Rank two**: Abel summation in both slots, then prime powers removed in both. -/
theorem assemble2 {N Q : ℕ} {c : ℕ → ℝ} {Cc E0 R z : ℝ} {lo0 hi0 lo1 hi1 : ℕ}
    (hN : 1 ≤ N) (hQ : Q ≤ N) (hc : ∀ d, |c d| ≤ Cc) (hz0 : z < lo0) (hz1 : z < lo1)
    (hlo0 : 2 ≤ lo0) (hlo1 : 2 ≤ lo1) (hlog0 : 1 ≤ Real.log lo0) (hlog1 : 1 ≤ Real.log lo1)
    (hle0 : lo0 ≤ hi0) (hle1 : lo1 ≤ hi1) (hE0 : 0 ≤ E0) (hR : 0 ≤ R)
    (hcore : ∀ t0 t1, lo0 ≤ t0 → t0 ≤ hi0 → lo1 ≤ t1 → t1 ≤ hi1 →
      |wErr N Q c (lamAF z lo0 t0 * lamAF z lo1 t1)| ≤ E0)
    (hR1 : ∀ t0 t1, lo0 ≤ t0 → t0 ≤ hi0 → lo1 ≤ t1 → t1 ≤ hi1 →
      Cc * (Real.log t1 * Real.log t0) * Real.sqrt
        (((Nat.sqrt t1 * Nat.log 2 t1 : ℝ) * ((Ico lo0 t0).card : ℝ)) *
          (12 * N * (1 + Real.log (2 * N)) ^ ExceptionalValues.exceptionalExponent 2 1)) ≤ R)
    (hR0 : ∀ t0 t1, lo0 ≤ t0 → t0 ≤ hi0 → lo1 ≤ t1 → t1 ≤ hi1 →
      Cc * (Real.log t0 * Real.log t1) * Real.sqrt
        (((Nat.sqrt t0 * Nat.log 2 t0 : ℝ) * ((Ico lo1 t1).card : ℝ)) *
          (12 * N * (1 + Real.log (2 * N)) ^ ExceptionalValues.exceptionalExponent 2 1)) ≤ R) :
    |wErr N Q c (slotAF lo0 hi0 * slotAF lo1 hi1)| ≤ E0 + 2 * R := by
  have hθ : ∀ t0 t1, lo0 ≤ t0 → t0 ≤ hi0 → lo1 ≤ t1 → t1 ≤ hi1 →
      |wErr N Q c (thetaAF lo1 t1 * thetaAF lo0 t0)| ≤ E0 + 2 * R := by
    intro t0 t1 a0 b0 a1 b1
    have a := wErr_theta_lam (lo := lo1) (t := t1) hN hQ hc hz1 (thetaAF lo0 t0) (Ico lo0 t0)
      (fun m hm => thetaAF_supp hm) (thetaAF_abs_le lo0 t0)
    have b := wErr_theta_lam (lo := lo0) (t := t0) hN hQ hc hz0 (lamAF z lo1 t1) (Ico lo1 t1)
      (fun m hm => lamAF_supp hm) (lamAF_abs_le z lo1 t1)
    rw [mul_comm (lamAF z lo1 t1) (thetaAF lo0 t0)] at a
    have e := hcore t0 t1 a0 b0 a1 b1
    have r1 := hR1 t0 t1 a0 b0 a1 b1
    have r0 := hR0 t0 t1 a0 b0 a1 b1
    have := abs_three_le (x := wErr N Q c (thetaAF lo1 t1 * thetaAF lo0 t0))
      (y := wErr N Q c (thetaAF lo0 t0 * lamAF z lo1 t1))
      (w := wErr N Q c (lamAF z lo0 t0 * lamAF z lo1 t1))
    linarith
  have hE : 0 ≤ E0 + 2 * R := by linarith
  have hθ1 : ∀ t0, lo0 ≤ t0 → t0 ≤ hi0 →
      |wErr N Q c (thetaAF lo0 t0 * slotAF lo1 hi1)| ≤ E0 + 2 * R := by
    intro t0 a0 b0
    rw [mul_comm]
    exact (abel_wErr N Q c (thetaAF lo0 t0) hlo1 hle1
      (fun t1 a1 b1 => hθ t0 t1 a0 b0 a1 b1)).trans (div_le_self hE hlog1)
  exact (abel_wErr N Q c _ hlo0 hle0 hθ1).trans (div_le_self hE hlog0)

end Goldbach1745928.V7.Transfer
