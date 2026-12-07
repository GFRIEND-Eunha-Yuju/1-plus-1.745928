import Goldbach1745928.V7.Transfer.LargeCoreDefs

/-!
# V7 §3.8: a medium cell as a multiple of a rough sequence

`cutAF lo hi (facAF z Y f) = λ_f · roughSeq z lo' hi' (f.1.fn U)` with `U = 2^r/2`,
`λ_f = log 2^r` for the `log` kind and `1` otherwise.
-/

open Finset
open scoped Classical ArithmeticFunction.Moebius

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction Lichtman

/-- The normalization of a factor. -/
noncomputable def facLam (f : SlotKind × ℕ) : ℝ :=
  if f.1 = SlotKind.log then Real.log ((2 : ℝ) ^ f.2) else 1

/-- The lower end of the rough interval. -/
def cellLo (lo : ℕ) (f : SlotKind × ℕ) : ℕ := max lo (2 ^ f.2 / 2 + 1)

/-- The upper end of the rough interval. -/
def cellHi (hi Y : ℕ) (f : SlotKind × ℕ) : ℕ :=
  min hi (if f.1 = SlotKind.mob then min (2 ^ f.2 + 1) (Y + 1) else 2 ^ f.2 + 1)

/-- The normalized complex coefficient of a medium cell. -/
noncomputable def cellSeq (z : ℝ) (lo hi Y : ℕ) (f : SlotKind × ℕ) : ℕ → ℂ :=
  roughSeq z (cellLo lo f) (cellHi hi Y f) (f.1.fn ((2 : ℝ) ^ f.2 / 2))

theorem facLam_pos {f : SlotKind × ℕ} (hr : 1 ≤ f.2) : 0 < facLam f := by
  unfold facLam
  split_ifs
  · exact Real.log_pos (one_lt_pow₀ (by norm_num) (by omega))
  · norm_num

theorem facLam_le {f : SlotKind × ℕ} {N : ℕ} (h : (2 : ℝ) ^ f.2 ≤ N) (hN : 1 ≤ Real.log N) :
    facLam f ≤ Real.log N := by
  unfold facLam
  split_ifs
  · exact Real.log_le_log (by positivity) h
  · exact hN

theorem cell_cond_iff (z : ℝ) (lo hi Y : ℕ) (f : SlotKind × ℕ) (n : ℕ) :
    ((lo ≤ n ∧ n < hi) ∧ (n ∈ dy f.2 ∧ HeathBrown.Rough z n ∧ (f.1 = SlotKind.mob → n ≤ Y))) ↔
      (cellLo lo f ≤ n ∧ n < cellHi hi Y f ∧ AllPrimeFactorsGt z n) := by
  rw [dy_eq, Finset.mem_Ioc]
  have hR : HeathBrown.Rough z n ↔ AllPrimeFactorsGt z n := Iff.rfl
  rw [hR]
  unfold cellLo cellHi
  obtain ⟨s, r⟩ := f
  cases s <;> simp only [reduceCtorEq, if_true, if_false, IsEmpty.forall_iff, forall_const,
    max_le_iff, lt_min_iff]
  all_goals
    generalize AllPrimeFactorsGt z n = P
    generalize (2 : ℕ) ^ r = R
    by_cases hP : P <;> simp only [hP, and_true, and_false, true_and, false_and] ; omega

theorem raw_eq_facLam_fn {f : SlotKind × ℕ} (hr : 1 ≤ f.2) (n : ℕ) :
    f.1.raw n = facLam f * f.1.fn ((2 : ℝ) ^ f.2 / 2) n := by
  obtain ⟨s, r⟩ := f
  have hl : Real.log ((2 : ℝ) ^ r) ≠ 0 := (facLam_pos (f := (SlotKind.log, r)) hr).ne'
  have h2 : 2 * ((2 : ℝ) ^ r / 2) = 2 ^ r := by ring
  cases s <;> simp only [SlotKind.raw, SlotKind.fn, facLam, reduceCtorEq, if_true, if_false,
    one_mul, h2]
  field_simp

theorem cellSeq_eq (z : ℝ) (lo hi Y : ℕ) {f : SlotKind × ℕ} (hr : 1 ≤ f.2) (n : ℕ) :
    ((cutAF lo hi (facAF z Y f) n : ℝ) : ℂ) = (facLam f : ℂ) * cellSeq z lo hi Y f n := by
  have key := cell_cond_iff z lo hi Y f n
  rw [cutAF_apply, facAF_apply]
  unfold cellSeq roughSeq
  by_cases h : cellLo lo f ≤ n ∧ n < cellHi hi Y f ∧ AllPrimeFactorsGt z n
  · obtain ⟨h1, h2⟩ := key.mpr h
    rw [if_pos h1, if_pos h2, if_pos h, raw_eq_facLam_fn hr]
    push_cast; rfl
  · rw [if_neg h, mul_zero]
    by_cases h1 : lo ≤ n ∧ n < hi
    · rw [if_pos h1, if_neg (fun h2 => h (key.mp ⟨h1, h2⟩))]; simp
    · rw [if_neg h1]; simp

theorem cellSeq_norm_le (z : ℝ) (lo hi Y : ℕ) (f : SlotKind × ℕ) (n : ℕ) :
    ‖cellSeq z lo hi Y f n‖ ≤ 1 := by
  unfold cellSeq roughSeq
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨s, r⟩ := f
    cases s
    · simp [SlotKind.fn]
    · simp only [SlotKind.fn]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    · simp only [SlotKind.fn]
      have h2 : 2 * ((2 : ℝ) ^ r / 2) = 2 ^ r := by ring
      rw [h2]
      have hn1 : 1 ≤ n := by
        have := h.1; dsimp only [cellLo] at this
        exact le_trans (Nat.le_add_left 1 _) (le_trans (le_max_right _ _) this)
      have hn2 : n ≤ 2 ^ r := by
        have := h.2.1
        simp only [cellHi, reduceCtorEq, if_false, lt_min_iff] at this; omega
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      have hn2' : (n : ℝ) ≤ 2 ^ r := by exact_mod_cast hn2
      have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn1'
      have hl : Real.log n ≤ Real.log ((2 : ℝ) ^ r) := Real.log_le_log (by linarith) hn2'
      rw [abs_div, abs_of_nonneg hl0, abs_of_nonneg (hl0.trans hl)]
      exact div_le_one_of_le₀ hl (hl0.trans hl)
  · simp

theorem cellSeq_rough {z : ℝ} {lo hi Y : ℕ} {f : SlotKind × ℕ} {n : ℕ}
    (h : cellSeq z lo hi Y f n ≠ 0) : AllPrimeFactorsGt z n := by
  unfold cellSeq roughSeq at h
  split_ifs at h with hc
  · exact hc.2.2
  · exact absurd rfl h

theorem cut_facAF_supp {z : ℝ} {lo hi Y : ℕ} {f : SlotKind × ℕ} {n : ℕ}
    (h : cutAF lo hi (facAF z Y f) n ≠ 0) : n ∈ dy f.2 := by
  rw [cutAF_apply, facAF_apply] at h
  split_ifs at h with h1 h2
  · exact h2.1
  · exact absurd rfl h
  · exact absurd rfl h

end Goldbach1745928.V7.Transfer
