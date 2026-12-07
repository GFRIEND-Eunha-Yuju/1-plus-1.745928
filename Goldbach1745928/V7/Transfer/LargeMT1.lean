import Goldbach1745928.V7.Transfer.LargeCoreDefs
import Goldbach1745928.V7.Transfer.LargeTau
import Goldbach1745928.V7.Transfer.LargeExc

/-!
# V7 §3.8 (`medium_term`), part 1: decoupling the cutoff by cells

For `α` supported below `Mc * s`, cut its range into cells `[j s, j s + s)`. The cutoff
`lo ≤ a h < t` is replaced on the cell `j` by `lo ≤ j s h ∧ (j s + s - 1) h < t`
(a condition on `h` alone). The difference is `mtErr`, supported on boundary pairs `mtBad`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- Restriction of an arithmetic function to a predicate. -/
noncomputable def mtSel (p : ℕ → Prop) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if p n then f n else 0, by simp⟩

theorem mtSel_apply (p : ℕ → Prop) (f : ArithmeticFunction ℝ) (n : ℕ) :
    mtSel p f n = if p n then f n else 0 := rfl

theorem mtSum_apply {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℝ) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ArithmeticFunction.add_apply, ih]

/-- The cell condition on `h` for the cell starting at `c` of length `s`. -/
def mtGood (lo t s c h : ℕ) : Prop := lo ≤ c * h ∧ (c + s - 1) * h < t

/-- A boundary pair: `a h ∈ [lo, t)` but the cell of `a` is not inside. -/
def mtBad (lo t s a h : ℕ) : Prop := lo ≤ a * h ∧ a * h < t ∧ ¬ mtGood lo t s (a / s * s) h

/-- The decoupling error. -/
noncomputable def mtErr (lo t s : ℕ) (α H : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun x => ∑ p ∈ x.divisorsAntidiagonal, if mtBad lo t s p.1 p.2 then α p.1 * H p.2 else 0,
    by simp⟩

theorem mtErr_apply (lo t s : ℕ) (α H : ArithmeticFunction ℝ) (x : ℕ) :
    mtErr lo t s α H x =
      ∑ p ∈ x.divisorsAntidiagonal, if mtBad lo t s p.1 p.2 then α p.1 * H p.2 else 0 := rfl

theorem mtGood_imp {lo t s a h : ℕ} (hs : 0 < s) (hg : mtGood lo t s (a / s * s) h) :
    lo ≤ a * h ∧ a * h < t := by
  obtain ⟨h1, h2⟩ := hg
  have e1 : a / s * s ≤ a := Nat.div_mul_le_self a s
  have e2 : a ≤ a / s * s + s - 1 := by
    have := Nat.lt_div_mul_add (a := a) hs; omega
  exact ⟨h1.trans (Nat.mul_le_mul_right h e1),
    lt_of_le_of_lt (Nat.mul_le_mul_right h e2) h2⟩

theorem mt_cell_sum {α H : ArithmeticFunction ℝ} {lo t s Mc : ℕ} (hs : 0 < s)
    (hα : ∀ a, α a ≠ 0 → a < Mc * s) (a h : ℕ) :
    ∑ j ∈ range Mc, cutAF (j * s) (j * s + s) α a * mtSel (mtGood lo t s (j * s)) H h =
      if mtGood lo t s (a / s * s) h then α a * H h else 0 := by
  by_cases ha : α a = 0
  · simp [cutAF_apply, ha]
  have hj : a / s ∈ range Mc := Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hs).mpr (hα a ha))
  rw [Finset.sum_eq_single (a / s)]
  · rw [cutAF_apply, if_pos ⟨Nat.div_mul_le_self a s, Nat.lt_div_mul_add hs⟩, mtSel_apply]
    split_ifs <;> simp
  · intro j _ hne
    rw [cutAF_apply, if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    exact hne (Nat.div_eq_of_lt_le h1 (by rw [Nat.succ_mul]; exact h2)).symm
  · intro h'; exact absurd hj h'

/-- **The cell decomposition.** -/
theorem mt_decomp {α H : ArithmeticFunction ℝ} {lo t s Mc : ℕ} (hs : 0 < s)
    (hα : ∀ a, α a ≠ 0 → a < Mc * s) :
    cutAF lo t (α * H) = ∑ j ∈ range Mc,
      cutAF (j * s) (j * s + s) α * mtSel (mtGood lo t s (j * s)) H + mtErr lo t s α H := by
  ext x
  rw [ArithmeticFunction.add_apply, cutAF_apply, mtErr_apply, mtSum_apply]
  simp_rw [ArithmeticFunction.mul_apply]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  have e : ∀ p ∈ x.divisorsAntidiagonal,
      ∑ j ∈ range Mc, cutAF (j * s) (j * s + s) α p.1 * mtSel (mtGood lo t s (j * s)) H p.2 +
        (if mtBad lo t s p.1 p.2 then α p.1 * H p.2 else 0) =
      if lo ≤ x ∧ x < t then α p.1 * H p.2 else 0 := by
    intro p hp
    obtain ⟨hx, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    rw [mt_cell_sum hs hα, ← hx]
    unfold mtBad
    by_cases hg : mtGood lo t s (p.1 / s * s) p.2
    · have := mtGood_imp hs hg
      rw [if_pos hg, if_neg (fun h => h.2.2 hg), if_pos this, add_zero]
    · rw [if_neg hg, zero_add]
      by_cases hc : lo ≤ p.1 * p.2 ∧ p.1 * p.2 < t
      · rw [if_pos ⟨hc.1, hc.2, hg⟩, if_pos hc]
      · rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), if_neg hc]
  rw [Finset.sum_congr rfl e]
  split_ifs <;> simp

end Goldbach1745928.V7.Transfer
