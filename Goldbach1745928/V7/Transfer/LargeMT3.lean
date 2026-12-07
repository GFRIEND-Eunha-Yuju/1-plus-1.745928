import Goldbach1745928.V7.Transfer.LargeMT2

/-!
# V7 §3.8 (`medium_term`), part 3: truncation of the second coefficient

`mtTrunc N k L β` keeps `β m` for `m < N` with `τ_k(m) ≤ L`. It is bounded by `C L` if
`|β| ≤ C τ_k` below `N`; the discarded part lives on `τ_{k+1}(n) > L`, a set of size
`≤ N (1 + log N)^k / L` (first divisor moment), handled by `wErr_exceptional`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- Truncation of `β` at `τ_k ≤ L`, below `N`. -/
noncomputable def mtTrunc (N k : ℕ) (L : ℝ) (β : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun m => if m < N ∧ (fouvryTau k m : ℝ) ≤ L then β m else 0, by simp⟩

theorem mtTrunc_apply (N k : ℕ) (L : ℝ) (β : ArithmeticFunction ℝ) (m : ℕ) :
    mtTrunc N k L β m = if m < N ∧ (fouvryTau k m : ℝ) ≤ L then β m else 0 := rfl

theorem mtTrunc_abs {N k : ℕ} {L C : ℝ} {β : ArithmeticFunction ℝ} (hβ : LTN N C k β)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (m : ℕ) : |mtTrunc N k L β m| ≤ C * L := by
  rw [mtTrunc_apply]
  split_ifs with h
  · exact (hβ m h.1).trans (mul_le_mul_of_nonneg_left h.2 hC)
  · rw [abs_zero]; positivity

/-- The large values of `τ_{k+1}` below `N`. -/
theorem mt_large_tau_card (N k : ℕ) {L : ℝ} (hL : 0 < L) :
    (((Ioc 0 N).filter fun n => L < (fouvryTau (k + 1) n : ℝ)).card : ℝ) ≤
      N * (1 + Real.log N) ^ k / L := by
  rw [le_div_iff₀ hL]
  calc (((Ioc 0 N).filter fun n => L < (fouvryTau (k + 1) n : ℝ)).card : ℝ) * L
      = ∑ _n ∈ (Ioc 0 N).filter fun n => L < (fouvryTau (k + 1) n : ℝ), L := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ (Ioc 0 N).filter fun n => L < (fouvryTau (k + 1) n : ℝ),
        (fouvryTau (k + 1) n : ℝ) :=
        Finset.sum_le_sum fun n hn => (Finset.mem_filter.mp hn).2.le
    _ ≤ ∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ _ := sum_fouvryTau_le k N

/-- **The truncation error.** -/
theorem mt_trunc_le {N Q : ℕ} {c : ℕ → ℝ} {Cc D : ℝ} (r k : ℕ) (hN : 1 ≤ N) (hQ : Q ≤ N)
    (hc : ∀ d, |c d| ≤ Cc) (hD : 0 ≤ D) {α β : ArithmeticFunction ℝ} {L : ℝ} (hL : 0 < L)
    (hT : LTN N D r (absAF α * absAF β)) :
    |wErr N Q c (α * (β - mtTrunc N k L β))| ≤ Cc * D * Real.sqrt ((N * (1 + Real.log N) ^ k / L) *
      (12 * N * (1 + Real.log (2 * N)) ^ ExceptionalValues.exceptionalExponent r 1)) := by
  have hW : 0 ≤ 12 * (N : ℝ) * (1 + Real.log (2 * N)) ^
      ExceptionalValues.exceptionalExponent r 1 := by
    have : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)
    positivity
  have hsub : ∀ m, (β - mtTrunc N k L β) m = if m < N ∧ (fouvryTau k m : ℝ) ≤ L then 0 else β m := by
    intro m
    rw [sub_eq_add_neg, ArithmeticFunction.add_apply, ArithmeticFunction.neg_apply, mtTrunc_apply]
    split_ifs <;> ring
  refine (wErr_exceptional_lt r hN hQ hc hD _
    ((Ioc 0 N).filter fun n => L < (fouvryTau (k + 1) n : ℝ)) (fun n hn hne => ?_)
    (fun n hn => ?_)).trans ?_
  · have hn' := Finset.mem_range.mp hn
    have hn0 : n ≠ 0 := by rintro rfl; exact hne (by simp)
    rw [ArithmeticFunction.mul_apply] at hne
    obtain ⟨p, hp, hpe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hx, _⟩ := Nat.mem_divisorsAntidiagonal.mp hp
    have h2 := right_ne_zero_of_mul hpe
    rw [hsub] at h2
    have hdvd : p.2 ∣ n := ⟨p.1, by rw [← hx]; ring⟩
    have hm : p.2 < N := lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd) hn'
    have hτ : L < (fouvryTau k p.2 : ℝ) := by
      by_contra h'; push Not at h'; rw [if_pos ⟨hm, h'⟩] at h2; exact h2 rfl
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.pos_of_ne_zero hn0, hn'.le⟩, ?_⟩
    exact hτ.trans_le (by exact_mod_cast fouvryTau_dvd_le hdvd hn0)
  · refine (abs_mul_apply_le _ _ n).trans (le_trans ?_ ((le_abs_self _).trans (hT n hn)))
    refine absAF_mul_mono (fun _ => le_rfl) (fun m => ?_) (fun _ => abs_nonneg _)
      (fun _ => abs_nonneg _) n
    rw [absAF_apply, absAF_apply, hsub]
    split_ifs
    · rw [abs_zero]; exact abs_nonneg _
    · exact le_rfl
  · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mt_large_tau_card N k hL) hW)) ?_
    exact mul_nonneg ((abs_nonneg _).trans (hc 0)) hD

/-- Pointwise scaling of the second factor. -/
noncomputable def mtScale (K : ℝ) (β : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun m => β m / K, by simp⟩

theorem wErr_mul_mtScale (N Q : ℕ) (c : ℕ → ℝ) {K : ℝ} (hK : K ≠ 0)
    (α β : ArithmeticFunction ℝ) :
    wErr N Q c (α * β) = K * wErr N Q c (α * mtScale K β) := by
  have e : ∀ n, (α * β) n = K * (α * mtScale K β) n := by
    intro n
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    change α p.1 * β p.2 = K * (α p.1 * (β p.2 / K))
    field_simp
  unfold wErr
  simp_rw [e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun n _ => by ring

end Goldbach1745928.V7.Transfer
