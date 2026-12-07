import Goldbach1745928.V7.Transfer.LargeDefs
import Goldbach1745928.V7.Transfer.DistExpand
import Goldbach1745928.V7.Transfer.DistBV
import Goldbach1745928.V7.Transfer.DistMean

/-!
# V7 §3.7: elementary reductions for large-slot boxes

* `wErr_mul_lincomb`: `wErr` is linear in the left Dirichlet factor.
* `abel_wErr`: partial summation `1_p = log p · (1/log p)` in one slot.
* `rank_le_two`: slots above `N^{1/3}` with products `< N` force rank `≤ 2`.
* `trueDisc_eq_wErr_one/two`: `trueDisc` is the `wErr` of the slot products.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction

theorem wErr_mul_lincomb {ι : Type*} (N Q : ℕ) (c : ℕ → ℝ) (s : Finset ι) (β : ι → ℝ)
    (G : ι → ArithmeticFunction ℝ) (F g : ArithmeticFunction ℝ)
    (hF : ∀ x, F x = ∑ t ∈ s, β t * G t x) :
    wErr N Q c (F * g) = ∑ t ∈ s, β t * wErr N Q c (G t * g) := by
  have hp : ∀ n, (F * g) n = ∑ t ∈ s, β t * (G t * g) n := by
    intro n
    simp_rw [ArithmeticFunction.mul_apply, hF, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  unfold wErr
  simp_rw [hp, Finset.sum_mul, Finset.mul_sum]
  calc _ = ∑ d ∈ Icc 1 Q, ∑ t ∈ s, ∑ n ∈ range N,
        c d * (β t * (G t * g) n * kern N d n) :=
        Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = _ := Finset.sum_comm.trans (Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun n _ => by ring)

/-- Telescoping: `b n = b m + ∑_{t ∈ [n, m)} (b t - b (t+1))`. -/
theorem telescope_le (b : ℕ → ℝ) {n m : ℕ} (h : n ≤ m) :
    b n = b m + ∑ t ∈ Ico n m, (b t - b (t + 1)) := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]; ring

/-- **Partial summation in one slot.** -/
theorem abel_wErr (N Q : ℕ) (c : ℕ → ℝ) (g : ArithmeticFunction ℝ) {lo hi : ℕ}
    (hlo : 2 ≤ lo) (hle : lo ≤ hi) {E : ℝ}
    (h : ∀ t, lo ≤ t → t ≤ hi → |wErr N Q c (thetaAF lo t * g)| ≤ E) :
    |wErr N Q c (slotAF lo hi * g)| ≤ E / Real.log lo := by
  set b : ℕ → ℝ := fun t => 1 / Real.log t with hb
  have hlog : ∀ t, lo ≤ t → 0 < Real.log t := fun t ht =>
    Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hanti : ∀ t, lo ≤ t → 0 ≤ b t - b (t + 1) := fun t ht => by
    simp only [hb]
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le (hlog t ht)
      (Real.log_le_log (by exact_mod_cast (show 0 < t by omega)) (by push_cast; linarith))
  -- the pointwise identity
  set β : Option ℕ → ℝ := fun o => match o with
    | none => b hi
    | some t => b t - b (t + 1)
  set G : Option ℕ → ArithmeticFunction ℝ := fun o => match o with
    | none => thetaAF lo hi
    | some t => thetaAF lo (t + 1)
  set s : Finset (Option ℕ) := insertNone (Ico lo hi)
  have hF : ∀ x, slotAF lo hi x = ∑ o ∈ s, β o * G o x := by
    intro x
    simp only [s, Finset.sum_insertNone, β, G]
    rw [slotAF_apply, thetaAF_apply]
    simp_rw [thetaAF_apply]
    by_cases hx : lo ≤ x ∧ x < hi ∧ x.Prime
    · rw [if_pos hx, if_pos hx]
      have hxl : 0 < Real.log x := hlog x hx.1
      have e : ∀ t ∈ Ico lo hi, (b t - b (t + 1)) *
          (if lo ≤ x ∧ x < t + 1 ∧ x.Prime then Real.log x else 0) =
          if x ≤ t then (b t - b (t + 1)) * Real.log x else 0 := by
        intro t ht
        rw [Finset.mem_Ico] at ht
        by_cases hxt : x ≤ t
        · rw [if_pos ⟨hx.1, by omega, hx.2.2⟩, if_pos hxt]
        · rw [if_neg (by omega), if_neg hxt, mul_zero]
      rw [Finset.sum_congr rfl e, ← Finset.sum_filter]
      have hf : (Ico lo hi).filter (fun t => x ≤ t) = Ico x hi := by
        ext t; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      rw [hf, ← Finset.sum_mul, ← add_mul, ← telescope_le b hx.2.1.le]
      simp only [hb]; field_simp
    · rw [if_neg hx, if_neg hx, mul_zero, zero_add]
      refine (Finset.sum_eq_zero fun t ht => ?_).symm
      rw [if_neg (fun h' => hx ⟨h'.1, by have := (Finset.mem_Ico.mp ht).2; omega, h'.2.2⟩),
        mul_zero]
  rw [wErr_mul_lincomb N Q c s β G _ g hF]
  calc |∑ o ∈ s, β o * wErr N Q c (G o * g)| ≤ ∑ o ∈ s, β o * E := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun o ho => ?_)
        rw [abs_mul]
        rcases o with _ | t
        · have hb0 : 0 ≤ b hi := by simp only [hb]; exact (one_div_pos.mpr (hlog hi hle)).le
          simp only [β, G]
          rw [abs_of_nonneg hb0]
          exact mul_le_mul_of_nonneg_left (h hi hle le_rfl) hb0
        · have ht : t ∈ Ico lo hi := by simpa [s] using ho
          rw [Finset.mem_Ico] at ht
          simp only [β, G]
          rw [abs_of_nonneg (hanti t ht.1)]
          exact mul_le_mul_of_nonneg_left (h (t + 1) (by omega) (by omega)) (hanti t ht.1)
    _ = (b hi + ∑ t ∈ Ico lo hi, (b t - b (t + 1))) * E := by
        simp only [s, Finset.sum_insertNone, β]; rw [add_mul, Finset.sum_mul]
    _ = E / Real.log lo := by
        rw [← telescope_le b hle]; simp only [hb]; ring

/-- Slots above `N^{1/3}` with products `< N`: rank at most two. -/
theorem rank_le_two {k N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (hN : 1 ≤ N) (b : Box k)
    (hlo : ∀ i, (N : ℝ) ^ (1 / 3 + δ / 8) < b.lo i) (hne : b.tuples.Nonempty)
    (hlt : ∀ p ∈ b.tuples, ∏ j, p j < N) : k ≤ 2 := by
  by_contra hk
  push Not at hk
  obtain ⟨p, hp⟩ := hne
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set a : ℝ := (N : ℝ) ^ (1 / 3 + δ / 8)
  have ha : 1 ≤ a := Real.one_le_rpow hN0 (by positivity)
  have hpj : ∀ j, a < (p j : ℝ) := fun j =>
    (hlo j).trans_le (by exact_mod_cast (Box.mem_tuples hp j).1)
  have hp1 : ∀ j, (1 : ℝ) ≤ p j := fun j => ha.trans (hpj j).le
  set i0 : Fin k := ⟨0, by omega⟩
  set i1 : Fin k := ⟨1, by omega⟩
  set i2 : Fin k := ⟨2, by omega⟩
  set T : Finset (Fin k) := {i0, i1, i2}
  have hT : ∏ j ∈ T, (p j : ℝ) ≤ ∏ j, (p j : ℝ) :=
    Finset.prod_le_prod_of_subset_of_one_le (Finset.subset_univ _) (fun j _ => by linarith [hp1 j]) fun j _ _ => hp1 j
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h02 : i0 ≠ i2 := by simp [i0, i2, Fin.ext_iff]
  have h12 : i1 ≠ i2 := by simp [i1, i2, Fin.ext_iff]
  have hTe : ∏ j ∈ T, (p j : ℝ) = p i0 * (p i1 * p i2) := by
    simp only [T]
    rw [Finset.prod_insert (by simp [h01, h02]), Finset.prod_insert (by simp [h12]),
      Finset.prod_singleton]
  have h3 : a ^ 3 < p i0 * (p i1 * p i2) := by
    have := mul_lt_mul'' (hpj i0) (mul_lt_mul'' (hpj i1) (hpj i2) (by linarith) (by linarith))
      (by linarith) (by positivity)
    nlinarith [this]
  have haN : (N : ℝ) ≤ a ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    calc (N : ℝ) = N ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN0 (by push_cast; linarith)
  have hlt' : (∏ j, (p j : ℝ)) < N := by exact_mod_cast hlt p hp
  linarith

end Goldbach1745928.V7.Transfer
