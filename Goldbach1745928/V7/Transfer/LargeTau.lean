import Goldbach1745928.V7.Transfer.LargePP

/-!
# Divisor-type bounds below `N` for Heath-Brown products

`LTN N C k f`: `|f n| ≤ C τ_k(n)` for all `n < N`. Closed under Dirichlet products.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- `|f n| ≤ C τ_k(n)` below `N`. -/
def LTN (N : ℕ) (C : ℝ) (k : ℕ) (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n < N, |f n| ≤ C * (fouvryTau k n : ℝ)

/-- Pointwise absolute value of an arithmetic function. -/
noncomputable def absAF (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => |f n|, by simp⟩

theorem absAF_apply (f : ArithmeticFunction ℝ) (n : ℕ) : absAF f n = |f n| := rfl

theorem LTN.abs {N : ℕ} {C : ℝ} {k : ℕ} {f : ArithmeticFunction ℝ} (h : LTN N C k f) :
    LTN N C k (absAF f) := fun n hn => by rw [absAF_apply, abs_abs]; exact h n hn

theorem abs_mul_apply_le (f g : ArithmeticFunction ℝ) (n : ℕ) :
    |(f * g) n| ≤ (absAF f * absAF g) n := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [abs_mul, absAF_apply, absAF_apply]

theorem absAF_mul_mono {f f' g g' : ArithmeticFunction ℝ} (hf : ∀ n, f n ≤ f' n)
    (hg : ∀ n, g n ≤ g' n) (hf0 : ∀ n, 0 ≤ f n) (hg0 : ∀ n, 0 ≤ g n) (n : ℕ) :
    (f * g) n ≤ (f' * g') n := by
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
  exact Finset.sum_le_sum fun x _ =>
    mul_le_mul (hf _) (hg _) (hg0 _) ((hf0 _).trans (hf _))

theorem LTN.mul {N : ℕ} {C C' : ℝ} {k j : ℕ} {f g : ArithmeticFunction ℝ}
    (hf : LTN N C k f) (hg : LTN N C' j g) (hC : 0 ≤ C) : LTN N (C * C') (k + j) (f * g) := by
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  have e : (fouvryTau (k + j) n : ℝ) =
      ∑ x ∈ n.divisorsAntidiagonal, (fouvryTau k x.1 : ℝ) * fouvryTau j x.2 := by
    unfold fouvryTau
    rw [pow_add, ArithmeticFunction.mul_apply]; push_cast; rfl
  rw [e, ArithmeticFunction.mul_apply, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x hx => ?_)
  obtain ⟨hx1, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 < N := lt_of_le_of_lt (Nat.le_of_dvd hn0 ⟨x.2, hx1.symm⟩) hn
  have h2 : x.2 < N := lt_of_le_of_lt (Nat.le_of_dvd hn0 ⟨x.1, by rw [← hx1]; ring⟩) hn
  rw [abs_mul]
  calc |f x.1| * |g x.2| ≤ (C * fouvryTau k x.1) * (C' * fouvryTau j x.2) :=
        mul_le_mul (hf _ h1) (hg _ h2) (abs_nonneg _) (mul_nonneg hC (Nat.cast_nonneg _))
    _ = _ := by ring

theorem fouvryTau_mono_order {k k' n : ℕ} (hk : k ≤ k') (hn : n ≠ 0) :
    fouvryTau k n ≤ fouvryTau k' n := by
  induction k', hk using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine ih.trans ?_
    rw [fouvryTau_succ]
    exact Finset.single_le_sum (f := fun d => fouvryTau m d) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self n hn)

theorem fouvryTau_dvd_le {k m n : ℕ} (hmn : m ∣ n) (hn : n ≠ 0) :
    fouvryTau k m ≤ fouvryTau (k + 1) n := by
  rw [fouvryTau_succ]
  exact Finset.single_le_sum (f := fun d => fouvryTau k d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨hmn, hn⟩)

theorem LTN.mono {N : ℕ} {C C' : ℝ} {k k' : ℕ} {f : ArithmeticFunction ℝ} (h : LTN N C k f)
    (hC0 : 0 ≤ C) (hC : C ≤ C') (hk : k ≤ k') : LTN N C' k' f := by
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  refine (h n hn).trans ?_
  have : (fouvryTau k n : ℝ) ≤ fouvryTau k' n := by
    exact_mod_cast fouvryTau_mono_order hk hn0.ne'
  calc C * (fouvryTau k n : ℝ) ≤ C * fouvryTau k' n := mul_le_mul_of_nonneg_left this hC0
    _ ≤ C' * fouvryTau k' n := mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _)

end Goldbach1745928.V7.Transfer
