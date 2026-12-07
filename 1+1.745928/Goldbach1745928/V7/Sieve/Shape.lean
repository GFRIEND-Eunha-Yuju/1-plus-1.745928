import Goldbach1745928.V7.Sieve.ProfStep

/-!
# Shape of the normalized profiles: `vf` concave on `[2, ∞)`, `vF` convex on `[1, ∞)`

`vf' = (vF(s-1) - vf(s))/s` and `-vF' = (vF(s) - vf(s-1))/s` are products of nonnegative
antitone factors.
-/

open Set

namespace Goldbach1745928.V7.Sieve

/-- A product of two nonnegative antitone functions is antitone. -/
theorem antitoneOn_mul_of_nonneg {g h : ℝ → ℝ} {D : Set ℝ} (hg : AntitoneOn g D)
    (hh : AntitoneOn h D) (hg0 : ∀ x ∈ D, 0 ≤ g x) (hh0 : ∀ x ∈ D, 0 ≤ h x) :
    AntitoneOn (fun x => g x * h x) D := fun x hx y hy hxy =>
  mul_le_mul (hg hx hy hxy) (hh hx hy hxy) (hh0 y hy) (hg0 x hx)

theorem vf_le_vF_gen {u v : ℝ} (hu : 1 ≤ u) (hv : 0 < v) : vf v ≤ vF u := by
  rcases le_or_gt 1 v with h | h
  · exact vf_le_vF_of hu h
  · rw [vf_eq_zero (by linarith)]
    exact (div_pos one_pos normConst_pos).le.trans (limit_le_vF hu)

theorem deriv_vf {s : ℝ} (hs : 2 < s) : deriv vf s = (vF (s - 1) - vf s) / s :=
  (hasDerivAt_vf hs).deriv

theorem concaveOn_vf : ConcaveOn ℝ (Ici 2) vf := by
  have hint : interior (Ici (2:ℝ)) = Ioi 2 := interior_Ici
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 2) continuous_vf.continuousOn ?_ ?_
  · rw [hint]; exact fun s hs => (hasDerivAt_vf hs).differentiableAt.differentiableWithinAt
  · rw [hint]
    have e : EqOn (deriv vf) (fun s => (vF (s - 1) - vf s) * (1 / s)) (Ioi 2) := fun s hs => by
      rw [deriv_vf hs]; ring
    refine AntitoneOn.congr ?_ e.symm
    refine antitoneOn_mul_of_nonneg ?_ ?_ ?_ ?_
    · intro x hx y hy hxy
      have h1 : vF (y - 1) ≤ vF (x - 1) := antitoneOn_vF (show (0:ℝ) < x - 1 by
        simp at hx; linarith) (show (0:ℝ) < y - 1 by simp at hy; linarith) (by linarith)
      have h2 : vf x ≤ vf y := monotoneOn_vf (show (0:ℝ) < x by simp at hx; linarith)
        (show (0:ℝ) < y by simp at hy; linarith) hxy
      linarith
    · intro x hx y hy hxy
      simp only [mem_Ioi] at hx hy
      exact one_div_le_one_div_of_le (by linarith) hxy
    · intro x hx; simp at hx
      have := vf_le_vF_gen (u := x - 1) (v := x) (by linarith) (by linarith); linarith
    · intro x hx; simp at hx; positivity

/-- The derivative of `vF` on `(1, ∞)`. -/
theorem hasDerivAt_vF_gen {u : ℝ} (hu : 1 < u) :
    HasDerivAt vF ((vf (u - 1) - vF u) / u) u := by
  rcases lt_or_ge 2 u with h | h
  · exact hasDerivAt_vF h
  · have := hasDerivAt_vF_small (u := u) (by linarith) (by linarith)
    refine this.congr_deriv ?_
    rw [vf_eq_zero (by linarith), vF_eq_inv (by linarith)]
    field_simp; ring

theorem convexOn_vF : ConvexOn ℝ (Ici 1) vF := by
  have hint : interior (Ici (1:ℝ)) = Ioi 1 := interior_Ici
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 1)
    (continuousOn_vF.mono fun x hx => by simp at hx ⊢; linarith) ?_ ?_
  · rw [hint]; exact fun s hs => (hasDerivAt_vF_gen hs).differentiableAt.differentiableWithinAt
  · rw [hint]
    have e : EqOn (deriv vF) (fun s => -((vF s - vf (s - 1)) * (1 / s))) (Ioi 1) := fun s hs => by
      rw [(hasDerivAt_vF_gen hs).deriv]; ring
    refine MonotoneOn.congr ?_ e.symm
    refine AntitoneOn.neg ?_
    refine antitoneOn_mul_of_nonneg ?_ ?_ ?_ ?_
    · intro x hx y hy hxy
      simp at hx hy
      have h1 : vF y ≤ vF x := antitoneOn_vF (show (0:ℝ) < x by linarith)
        (show (0:ℝ) < y by linarith) hxy
      have h2 : vf (x - 1) ≤ vf (y - 1) := by
        rcases le_or_gt (x - 1) 0 with h0 | h0
        · rw [vf_eq_zero (by linarith)]; exact vf_nonneg (by linarith)
        · exact monotoneOn_vf h0 (show (0:ℝ) < y - 1 by linarith) (by linarith)
      linarith
    · intro x hx y hy hxy
      simp at hx hy
      exact one_div_le_one_div_of_le (by linarith) hxy
    · intro x hx; simp at hx
      rcases le_or_gt (x - 1) 0 with h0 | h0
      · rw [vf_eq_zero (by linarith)]; linarith [limit_le_vF hx.le, div_pos one_pos normConst_pos]
      · have := vf_le_vF_gen (u := x) (v := x - 1) hx.le h0; linarith
    · intro x hx; simp at hx; positivity

end Goldbach1745928.V7.Sieve
