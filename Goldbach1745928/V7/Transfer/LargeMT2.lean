import Goldbach1745928.V7.Transfer.LargeMT1

/-!
# V7 §3.8 (`medium_term`), part 2: the boundary error

`mtErr * G` is supported on `x g` with `x` within `w = s t / u` of `lo` or `t`; it is
divisor-bounded, so `wErr_exceptional` applies (`mt_boundary_le`).
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- `wErr_exceptional` with the divisor bound only below `N`. -/
theorem wErr_exceptional_lt {N Q : ℕ} {c : ℕ → ℝ} {Cc D : ℝ} (r : ℕ) (hN : 1 ≤ N) (hQ : Q ≤ N)
    (hc : ∀ d, |c d| ≤ Cc) (hD : 0 ≤ D) (f : ArithmeticFunction ℝ) (S : Finset ℕ)
    (hS : ∀ n ∈ range N, f n ≠ 0 → n ∈ S) (hf : ∀ n < N, |f n| ≤ D * (fouvryTau r n : ℝ)) :
    |wErr N Q c f| ≤ Cc * D * Real.sqrt ((S.card : ℝ) *
      (12 * N * (1 + Real.log (2 * N)) ^ ExceptionalValues.exceptionalExponent r 1)) := by
  have e : wErr N Q c f = wErr N Q c (cutAF 0 N f) := by
    unfold wErr
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [cutAF_apply, if_pos ⟨Nat.zero_le _, Finset.mem_range.mp hn⟩]
  rw [e]
  refine wErr_exceptional r hN hQ hc _ S (fun n hn h => hS n hn ?_) (fun n => ?_)
  · rwa [cutAF_apply, if_pos ⟨Nat.zero_le _, Finset.mem_range.mp hn⟩] at h
  · rw [cutAF_apply]
    split_ifs with h
    · exact hf n h.2
    · rw [abs_zero]; positivity

theorem mtErr_abs_le (lo t s : ℕ) (α H : ArithmeticFunction ℝ) (x : ℕ) :
    |mtErr lo t s α H x| ≤ (absAF α * absAF H) x := by
  rw [mtErr_apply, ArithmeticFunction.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  rw [absAF_apply, absAF_apply]
  split_ifs
  · rw [abs_mul]
  · rw [abs_zero]; positivity

theorem mtErr_supp {lo t s : ℕ} {α H : ArithmeticFunction ℝ} {x : ℕ}
    (h : mtErr lo t s α H x ≠ 0) : ∃ a h', a * h' = x ∧ mtBad lo t s a h' ∧ α a ≠ 0 := by
  rw [mtErr_apply] at h
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split_ifs at hne with hb
  · exact ⟨p.1, p.2, (Nat.mem_divisorsAntidiagonal.mp hp).1, hb, left_ne_zero_of_mul hne⟩
  · exact absurd rfl hne

/-- Boundary pairs lie near `lo` or `t`. -/
theorem mtBad_mem {lo t s u a h : ℕ} (hs : 0 < s) (hu : 0 < u) (hua : u < a)
    (hb : mtBad lo t s a h) :
    a * h ∈ Ico lo (lo + s * t / u) ∪ Ico (t - s * t / u) t := by
  obtain ⟨h1, h2, hg⟩ := hb
  have hw : (s - 1) * h ≤ s * t / u := by
    rw [Nat.le_div_iff_mul_le hu]
    have : h * u ≤ a * h := by rw [mul_comm a]; exact Nat.mul_le_mul_left h hua.le
    calc (s - 1) * h * u = (s - 1) * (h * u) := by ring
      _ ≤ s * t := Nat.mul_le_mul (Nat.sub_le s 1) (by omega)
  set c := a / s * s
  have e1 : c ≤ a := Nat.div_mul_le_self a s
  have e2 : a ≤ c + (s - 1) := by
    have := Nat.lt_div_mul_add (a := a) hs; omega
  have e2' : a * h ≤ c * h + (s - 1) * h := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right h e2
  have e3 : (c + s - 1) * h ≤ a * h + (s - 1) * h := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right h (by omega)
  unfold mtGood at hg
  rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_Ico]
  by_cases hc : lo ≤ c * h
  · right
    have : t ≤ (c + s - 1) * h := by
      by_contra h'; exact hg ⟨hc, by omega⟩
    omega
  · left; omega

theorem mtBad_card (lo t s u lo₂ t₂ : ℕ) :
    ((((Ico lo (lo + s * t / u) ∪ Ico (t - s * t / u) t) ×ˢ Ico lo₂ t₂).image
      fun q : ℕ × ℕ => q.1 * q.2).card : ℝ) ≤ 2 * (s * t / u : ℕ) * (t₂ - lo₂ : ℕ) := by
  refine (Nat.cast_le.mpr Finset.card_image_le).trans ?_
  rw [Finset.card_product, Nat.card_Ico]
  push_cast
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  generalize s * t / u = w
  have := Finset.card_union_le (Ico lo (lo + w)) (Ico (t - w) t)
  rw [Nat.card_Ico, Nat.card_Ico] at this
  have : ((Ico lo (lo + w) ∪ Ico (t - w) t).card : ℝ) ≤
      ((w + w : ℕ) : ℝ) := by exact_mod_cast (this.trans (by omega))
  push_cast at this ⊢; linarith

/-- **The boundary error.** -/
theorem mt_boundary_le {N Q : ℕ} {c : ℕ → ℝ} {Cc D : ℝ} (k : ℕ) (hN : 1 ≤ N) (hQ : Q ≤ N)
    (hc : ∀ d, |c d| ≤ Cc) (hD : 0 ≤ D) {α H G : ArithmeticFunction ℝ} {lo t s u lo₂ t₂ : ℕ}
    (hs : 0 < s) (hu : 0 < u) (hα : ∀ a, α a ≠ 0 → u < a)
    (hG : ∀ m, G m ≠ 0 → lo₂ ≤ m ∧ m < t₂)
    (hT : LTN N D k (absAF α * absAF H * absAF G)) :
    |wErr N Q c (mtErr lo t s α H * G)| ≤ Cc * D * Real.sqrt ((2 * (s * t / u : ℕ) *
      (t₂ - lo₂ : ℕ)) * (12 * N * (1 + Real.log (2 * N)) ^
        ExceptionalValues.exceptionalExponent k 1)) := by
  have hW : 0 ≤ 12 * (N : ℝ) * (1 + Real.log (2 * N)) ^
      ExceptionalValues.exceptionalExponent k 1 := by
    have : 0 ≤ Real.log (2 * N) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)
    positivity
  refine (wErr_exceptional_lt k hN hQ hc hD _ ((((Ico lo (lo + s * t / u) ∪
    Ico (t - s * t / u) t) ×ˢ Ico lo₂ t₂).image (fun q : ℕ × ℕ => q.1 * q.2)))
    (fun n _ hn => ?_) (fun n hn => ?_)).trans ?_
  · rw [ArithmeticFunction.mul_apply] at hn
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨a, h', hx, hb, ha⟩ := mtErr_supp (left_ne_zero_of_mul hne)
    have hg := hG _ (right_ne_zero_of_mul hne)
    refine Finset.mem_image.mpr ⟨(p.1, p.2), Finset.mem_product.mpr ⟨?_, Finset.mem_Ico.mpr hg⟩,
      (Nat.mem_divisorsAntidiagonal.mp hp).1⟩
    rw [← hx]; exact mtBad_mem hs hu (hα a ha) hb
  · refine le_trans ?_ (hT n hn)
    refine (abs_mul_apply_le _ _ n).trans (le_trans ?_ (le_abs_self _))
    refine absAF_mul_mono (f := absAF (mtErr lo t s α H)) (g := absAF G) (fun x => ?_)
      (fun _ => le_rfl) (fun _ => abs_nonneg _) (fun _ => abs_nonneg _) n
    rw [absAF_apply]; exact mtErr_abs_le lo t s α H x
  · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mtBad_card lo t s u lo₂ t₂) hW)) ?_
    exact mul_nonneg ((abs_nonneg _).trans (hc 0)) hD

end Goldbach1745928.V7.Transfer
