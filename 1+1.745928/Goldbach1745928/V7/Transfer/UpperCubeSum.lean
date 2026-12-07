import Goldbach1745928.V7.Transfer.UpperGrid

/-!
# Cube tests bound the total sum

`sum_lt_of_cubeOKl`: a nonempty weakly decreasing nonnegative list passing the cube tests at
level `cap` has sum `< cap`.
-/

namespace Goldbach1745928.V7.Transfer

theorem cubeOKl_head {cap a : ℝ} {l : List ℝ} (h : cubeOKl cap (a :: l)) : 3 * a < cap := by
  have := h 0 (by simp) (by decide)
  simpa using this

theorem cubeOKl_tail2 {cap a b : ℝ} {l : List ℝ} (h : cubeOKl cap (a :: b :: l)) :
    cubeOKl (cap - a - b) l := by
  intro k hk hkev
  have := h (k + 2) (by simp; omega) (by rcases hkev with ⟨m, rfl⟩; exact ⟨m + 1, by ring⟩)
  simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ] at this
  linarith

theorem sum_lt_of_cubeOKl : ∀ (n : ℕ) {cap : ℝ} {l : List ℝ}, l.length ≤ n → l ≠ [] →
    l.Pairwise (· ≥ ·) → (∀ v ∈ l, 0 ≤ v) → cubeOKl cap l → l.sum < cap
  | 0, _, l, hn, hne, _, _, _ => by
    exact absurd (List.length_eq_zero_iff.mp (by omega)) hne
  | n + 1, cap, l, hn, hne, hpw, hpos, hc => by
    match l, hne with
    | [a], _ =>
      have h3 := cubeOKl_head hc
      have ha := hpos a (by simp)
      simp; linarith
    | a :: b :: rest, _ =>
      have h3 := cubeOKl_head hc
      have hba : b ≤ a := List.rel_of_pairwise_cons hpw (by simp)
      have hb := hpos b (by simp)
      by_cases hr : rest = []
      · subst hr; simp; linarith
      · have ih := sum_lt_of_cubeOKl n (l := rest) (by simp at hn; omega) hr
          ((List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).2)
          (fun v hv => hpos v (by simp [hv])) (cubeOKl_tail2 hc)
        simp only [List.sum_cons]; linarith

/-- Sum bound, allowing the empty list. -/
theorem sum_le_of_cubeOKl {cap : ℝ} (hcap : 0 ≤ cap) {l : List ℝ} (hpw : l.Pairwise (· ≥ ·))
    (hpos : ∀ v ∈ l, 0 ≤ v) (hc : cubeOKl cap l) : l.sum ≤ cap := by
  rcases eq_or_ne l [] with rfl | hne
  · simpa using hcap
  · exact (sum_lt_of_cubeOKl l.length le_rfl hne hpw hpos hc).le

end Goldbach1745928.V7.Transfer
