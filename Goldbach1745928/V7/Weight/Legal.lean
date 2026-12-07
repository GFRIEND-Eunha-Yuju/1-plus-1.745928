import Goldbach1745928.V7.Weight.TransferDraft
import Goldbach1745928.V7.Transfer.LocalLegal

/-!
# Draft legality `CapLegal` ⇒ sowon's `LegalNear` (rank-one boxes)

`capLegal_near`: at a point `t` of a `MarkedData` domain, the pointwise rule `CapLegal`
gives legal levels `T(t) - λ` uniformly near `t` (BV branch, subset branch, three-variable
branch), using `Transfer.legalNear_half`, `legalNear_subset`, `legalNear_three`.
-/

namespace Goldbach1745928.V7.Weight

open Finset Transfer Goldbach1745928.ModulusFactorization

theorem exists_margin {ι : Type*} [Fintype ι] (g : ι → ℝ) (hg : ∀ i, 0 < g i) :
    ∃ μ > 0, ∀ i, μ ≤ g i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨j, -, hj⟩ := Finset.exists_min_image univ g univ_nonempty
    exact ⟨g j, hg j, fun i => hj i (mem_univ i)⟩

theorem capV1_eq_oneCap (s : ℝ) : capV1 s = oneCap 1 s := by
  unfold capV1 oneCap theta
  rw [min_assoc]
  congr 2
  · ring
  · ring

theorem capW_eq_threeW (x y z : ℝ) : capW x y z = threeW 1 x y z := by
  unfold capW threeW psi activation theta
  rw [min_assoc, show (5 - 1 * (7 / 32 : ℝ) - 3 * z) / 8 = 153 / 256 - 3 * z / 8 by ring]

theorem selMarks_succ {n : ℕ} (q : Fin (n + 1) → Bool) (t : Fin (n + 1) → ℝ) :
    selMarks q t = if q 0 then t 0 :: selMarks (fun i => q i.succ) (fun i => t i.succ)
      else selMarks (fun i => q i.succ) (fun i => t i.succ) := by
  unfold selMarks
  rw [List.finRange_succ, List.filter_cons, List.filter_map]
  split_ifs <;> simp [List.map_map, Function.comp_def]

/-- Square tests of selected marks in `Fin`-sum form. -/
theorem squareTests_sel_iff : ∀ {r : ℕ} (q : Fin r → Bool) (t : Fin r → ℝ) (c : ℝ),
    SquareTests id c (selMarks q t) ↔
      ∀ j : Fin r, q j = true →
        (∑ i ∈ univ.filter (fun i => i < j ∧ q i = true), t i) + 2 * t j ≤ c
  | 0, q, t, c => by simp [selMarks, SquareTests]
  | n + 1, q, t, c => by
    rw [selMarks_succ, Fin.forall_fin_succ]
    have key : ∀ (c' : ℝ), (SquareTests id c' (selMarks (fun i => q i.succ) (fun i => t i.succ))
        ↔ ∀ j : Fin n, q j.succ = true →
          (∑ i ∈ univ.filter (fun i => i < j ∧ q i.succ = true), t i.succ) + 2 * t j.succ ≤ c') :=
      fun c' => squareTests_sel_iff _ _ c'
    have hsum : ∀ j : Fin n, (∑ i ∈ univ.filter (fun i => i < j.succ ∧ q i = true), t i) =
        (if q 0 = true then t 0 else 0) +
          ∑ i ∈ univ.filter (fun i => i < j ∧ q i.succ = true), t i.succ := by
      intro j
      simp only [Finset.sum_filter, Fin.sum_univ_succ, Fin.succ_pos, true_and,
        Fin.succ_lt_succ_iff]
    have h0 : (∑ i ∈ univ.filter (fun i : Fin (n + 1) => i < 0 ∧ q i = true), t i) = 0 := by
      simp
    by_cases hq : q 0 = true
    · simp only [hq, if_true, SquareTests, id]
      rw [key]
      simp only [h0, zero_add, forall_const, hsum, hq, if_true]
      exact and_congr Iff.rfl (forall_congr' fun j => imp_congr Iff.rfl
        ⟨fun h => by linarith, fun h => by linarith⟩)
    · simp only [hq, Bool.false_eq_true, if_false, IsEmpty.forall_iff, true_and, hsum,
        zero_add]
      exact key c

theorem MarkedData.z_continuousWithinAt {r : ℕ} (M : MarkedData r) {t : Fin r → ℝ}
    (ht : t ∈ M.D) : ContinuousWithinAt M.z M.D t :=
  (M.continuousOn_z t (subset_closure ht)).mono subset_closure

theorem MarkedData.slotBound_cont {r : ℕ} (M : MarkedData r) {t : Fin r → ℝ}
    (ht : t ∈ M.D) (k : ℕ) :
    ContinuousWithinAt (fun t' => slotBound t' (M.z t') k) M.D t := by
  unfold slotBound
  by_cases hk : k < r
  · simp only [hk, dif_pos]; exact (continuous_apply _).continuousWithinAt
  · simp only [hk, dif_neg, not_false_eq_true]; exact M.z_continuousWithinAt ht

/-- Pointwise `CapLegal` at `t ∈ D` gives levels `T(t) - λ` legal near `t`. -/
theorem capLegal_near {r : ℕ} (M : MarkedData r) {upper : Bool} {t : Fin r → ℝ}
    (ht : t ∈ M.D) : LegalNear 1 upper M.z (M.T t) t := by
  rcases M.legal t ht with hT | ⟨hT, hsq, hrule⟩
  · exact legalNear_half hT
  obtain ⟨μ1, hμ1, hm1⟩ := exists_margin
    (fun j : Fin r => M.T t - ((∑ i ∈ univ.filter (· < j), t i) + 2 * t j))
    (fun j => by linarith [hsq j])
  have hsqL : SquareTests id (M.T t - μ1) (List.ofFn t) :=
    (squareTests_ofFn_iff t _).mpr (fun j => by linarith [hm1 j])
  rcases hrule with ⟨I, -, hcap, hcomp⟩ | ⟨h0, hmu, hw⟩
  · obtain ⟨μ2, hμ2, hm2⟩ := exists_margin
      (fun j : {j : Fin r // j ∉ I} => M.T t - ((∑ i ∈ I, t i) +
        (∑ i ∈ univ.filter (fun i => i < j.1 ∧ i ∉ I), t i) + 2 * t j.1))
      (fun j => by linarith [hcomp j.1 j.2])
    refine legalNear_subset (fun i => decide (i ∈ I)) hT (lt_min hμ1 hμ2) ?_ ?_ ?_
    · rw [selMarks_sum, ← capV1_eq_oneCap]; exact hcap
    · exact squareTests_mono id (by linarith [min_le_left μ1 μ2]) hsqL
    · rw [selMarks_sum]
      change SquareTests id _ (selMarks (fun i => !decide (i ∈ I)) t)
      rw [squareTests_sel_iff]
      intro j hj
      have hj' : j ∉ I := by simpa using hj
      have := hm2 ⟨j, hj'⟩
      have e : univ.filter (fun i => i < j ∧ (!decide (i ∈ I)) = true) =
          univ.filter (fun i => i < j ∧ i ∉ I) := by ext; simp
      rw [e]
      simp only at this
      linarith [min_le_right μ1 μ2]
  · obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    have hanti : ∀ i j : Fin (n + 1), i.val ≤ j.val → t j ≤ t i :=
      fun i j hij => (M.decreasing t ht).antitone (Fin.le_def.mpr hij)
    refine legalNear_three (fun t' => slotBound t' (M.z t') 1)
      (fun t' => slotBound t' (M.z t') 2) ?_ (by unfold mu at hmu; exact hmu) hT
      (by rw [← capW_eq_threeW]; exact hw) hμ1 hsqL
    have hh := M.h_pos
    have hzge := M.cutoff_ge t ht
    refine ⟨by linarith [M.marks_ge t ht 0], ?_, ?_, ?_, ?_, ?_⟩
    · unfold slotBound; split_ifs
      · linarith [M.marks_ge t ht ⟨2, by assumption⟩]
      · linarith
    · unfold slotBound; split_ifs
      · exact M.cutoff_le t ht _
      · exact le_rfl
    · unfold slotBound; split_ifs
      · exact M.cutoff_le t ht _
      · exact le_rfl
    · intro q hq
      rw [List.mem_ofFn] at hq
      obtain ⟨i, rfl⟩ := hq
      have h1 : 1 < n + 1 := by have := i.2; omega
      unfold slotBound; rw [dif_pos h1]
      exact hanti _ _ (by simp)
    · intro q hq
      cases n with
      | zero => simp at hq
      | succ m =>
        rw [List.ofFn_succ, List.tail_cons, List.mem_ofFn] at hq
        obtain ⟨i, rfl⟩ := hq
        have h2 : 2 < m + 1 + 1 := by have := i.2; omega
        unfold slotBound; rw [dif_pos h2]
        exact hanti _ _ (by simp)

/-- `UniformLegal c` at `t` gives legal levels at every `t'` with `(r + 2)|t' - t| ≤ c/16`,
for every `δ ≤ min (c/16) 10⁻⁵` (residual cutoff at the base point). -/
theorem legalLevel_of_uniformLegal {r : ℕ} {c δ η z T : ℝ} {t t' : Fin r → ℝ}
    (hdec : StrictAnti t) (hz0 : 0 ≤ z) (hzt : ∀ i, z ≤ t i)
    (_hc : 0 < c) (hδ : 0 < δ) (hδc : δ ≤ c / 16) (hδm : δ ≤ 1 / 100000)
    (hη : 0 ≤ η) (hηc : ((r : ℝ) + 2) * η ≤ c / 16) (ht' : ∀ i, |t' i - t i| ≤ η)
    (h : UniformLegal c t z T) : LegalLevel δ 1 true T (List.ofFn t') z := by
  rcases h with hb | ⟨hT, hsq, hrule⟩
  · exact legalLevel_belowHalf (by linarith)
  by_cases hb : T ≤ 1 / 2 - δ
  · exact legalLevel_belowHalf hb
  push Not at hb
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrη : (r : ℝ) * η ≤ c / 16 := by nlinarith
  have hη1 : η ≤ c / 32 := by nlinarith
  have hsq0 : SquareTests id (T - c) (List.ofFn t) :=
    (squareTests_ofFn_iff t _).mpr (fun j => (hsq j).le)
  have hsqL : SquareTests id T (List.ofFn t') :=
    squareTests_mono id (by linarith) (squareTests_ofFn_perturb hη ht' hsq0)
  have hc' : ∀ i, t' i ≤ t i + η := fun i => by linarith [le_abs_self (t' i - t i), ht' i]
  rcases hrule with ⟨I, -, hcap, hcomp⟩ | ⟨h0, hc0, hmu, hw⟩
  · set p : Fin r → Bool := fun i => decide (i ∈ I) with hp
    have hlen_s : (((List.finRange r).filter p).length : ℝ) ≤ r := by
      exact_mod_cast (List.length_filter_le p _).trans (List.length_finRange).le
    have hlen_c : (((List.finRange r).filter fun i => !p i).length : ℝ) ≤ r := by
      exact_mod_cast (List.length_filter_le _ _).trans (List.length_finRange).le
    have hs : |(selMarks p t').sum - (selMarks p t).sum| ≤ r * η :=
      (sum_map_perturb t t' _ (fun i _ => ht' i)).trans
        (mul_le_mul_of_nonneg_right hlen_s hη)
    have hs1 := abs_le.mp hs
    have hcη := mul_le_mul_of_nonneg_right hlen_c hη
    have hcrit : CriticalInterval (1 + δ) (T + 2 * δ) (selMarks p t').sum := by
      rw [criticalInterval_iff_cap]
      have := oneCap_perturb (s := (selMarks p t).sum) (s' := (selMarks p t').sum) hδ.le
      have e : (selMarks p t).sum = ∑ i ∈ I, t i := selMarks_sum I t
      rw [capV1_eq_oneCap, ← e] at hcap
      linarith
    have hcomp0 : SquareTests id (T - c - (selMarks p t).sum) (cmpMarks p t) := by
      rw [selMarks_sum]
      change SquareTests id _ (selMarks (fun i => !decide (i ∈ I)) t)
      rw [squareTests_sel_iff]
      intro j hj
      have hj' : j ∉ I := by simpa using hj
      have := hcomp j hj'
      have e : univ.filter (fun i => i < j ∧ (!decide (i ∈ I)) = true) =
          univ.filter (fun i => i < j ∧ i ∉ I) := by ext; simp
      rw [e]
      linarith
    have hcompL : SquareTests id (T - (selMarks p t').sum) (cmpMarks p t') := by
      have := squareTests_map_perturb t t' hη ((List.finRange r).filter fun i => !p i)
        (fun i _ => hc' i) hcomp0
      exact squareTests_mono id (by linarith) this
    exact legalLevel_of_selected hδ hδm (by linarith) (by linarith)
      (ofFn_perm_sel_cmp p t') hcrit hsqL hcompL
  · obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    have hanti : ∀ i j : Fin (n + 1), i.val ≤ j.val → t j ≤ t i :=
      fun i j hij => hdec.antitone (Fin.le_def.mpr hij)
    have ht0 : (⟨0, h0⟩ : Fin (n + 1)) = 0 := rfl
    rw [ht0] at hc0 hmu hw
    have hθ : theta = 7 / 32 := rfl
    unfold mu at hmu
    have h00 := abs_le.mp (ht' 0)
    rw [List.ofFn_succ] at hsqL ⊢
    by_cases hm : T + 2 * δ ≤ (1 + t' 0) / 2
    · refine legalLevel_of_oneCap hδ hδm (by linarith) (by linarith) ?_ hsqL
      rw [oneCap_small (by linarith) (by rw [hθ]; nlinarith)]
      exact hm
    push Not at hm
    set Y := slotBound t z 1
    set Z := slotBound t z 2
    rw [capW_eq_threeW] at hw
    have hcap : T + c ≤ min ((66 - 34 * Z) / 107)
        (min ((5 - 1 * theta - 3 * Z) / 8) (1 - 2 * Y)) := by
      unfold threeW activation at hw
      split_ifs at hw
      · exact hw
      · linarith
    simp only [le_min_iff] at hcap
    obtain ⟨hA1, hA2, hA3⟩ := hcap
    rw [hθ] at hA2
    have hZ0 : 0 ≤ Z := by
      simp only [Z]; unfold slotBound; split_ifs
      · exact hz0.trans (hzt _)
      · exact hz0
    have hYt : ∀ q ∈ List.ofFn (fun i : Fin n => t i.succ), q ≤ Y := by
      intro q hq
      rw [List.mem_ofFn] at hq
      obtain ⟨i, rfl⟩ := hq
      have h1 : 1 < n + 1 := by have := i.2; omega
      simp only [Y]; unfold slotBound; rw [dif_pos h1]
      exact hanti _ _ (by simp)
    have hZt : ∀ q ∈ (List.ofFn (fun i : Fin n => t i.succ)).tail, q ≤ Z := by
      intro q hq
      cases n with
      | zero => simp at hq
      | succ m =>
        rw [List.ofFn_succ, List.tail_cons, List.mem_ofFn] at hq
        obtain ⟨i, rfl⟩ := hq
        have h2 : 2 < m + 1 + 1 := by have := i.2; omega
        simp only [Z]; unfold slotBound; rw [dif_pos h2]
        exact hanti _ _ (by simp)
    have hzY : z ≤ Y := by
      simp only [Y]; unfold slotBound; split_ifs
      · exact hzt _
      · exact le_rfl
    have hzZ : z ≤ Z := by
      simp only [Z]; unfold slotBound; split_ifs
      · exact hzt _
      · exact le_rfl
    refine legalLevel_of_threeMin (y := Y + η) (z₃ := Z + η) hδ hδm (by linarith)
      (by linarith) (by linarith) ?_ (by linarith) (by linarith) (by linarith) ?_
      (ofFn_perturb_le (fun i => hc' i.succ) hYt)
      (ofFn_tail_perturb_le (fun i => hc' i.succ) hZt) (by linarith) (by linarith) hsqL
    · rw [hθ]; nlinarith
    · rw [hθ]; nlinarith

end Goldbach1745928.V7.Weight
