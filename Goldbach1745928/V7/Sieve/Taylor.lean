import Mathlib

/-!
# Second-order Taylor steps with a bounded second derivative

If `φ' = ψ` and `ψ' ≤ M` on `(a, b)`, then `φ b ≤ φ a + (b - a) ψ a + (b - a)² M / 2`
(and the mirror bound for `ψ' ≥ m`). Used by the directed profile tables.
-/

open Set

namespace Goldbach1745928.V7.Sieve

/-- Monotonicity from a nonnegative derivative on `(a, b)`, in `HasDerivAt` form. -/
theorem taylor_mono {g g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn g (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t) (hn : ∀ t ∈ Ioo a b, 0 ≤ g' t) :
    g a ≤ g b := by
  have hD : ∀ t ∈ interior (Icc a b), HasDerivAt g (g' t) t := by
    rw [interior_Icc]; exact hd
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hc
    (fun t ht => (hD t ht).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  rw [(hD t ht).deriv]; rw [interior_Icc] at ht; exact hn t ht

theorem taylor_upper {φ ψ ψ' : ℝ → ℝ} {a b M : ℝ} (hab : a ≤ b)
    (hφc : ContinuousOn φ (Icc a b)) (hφ : ∀ t ∈ Ioo a b, HasDerivAt φ (ψ t) t)
    (hψc : ContinuousOn ψ (Icc a b)) (hψ : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψ' t) t)
    (hM : ∀ t ∈ Ioo a b, ψ' t ≤ M) :
    φ b ≤ φ a + (b - a) * ψ a + (b - a) ^ 2 / 2 * M := by
  -- first `ψ t ≤ ψ a + M (t - a)` on `[a, b]`
  have h1 : ∀ t ∈ Icc a b, ψ t ≤ ψ a + M * (t - a) := by
    intro t ht
    have := taylor_mono (g := fun u => ψ a + M * (u - a) - ψ u) (g' := fun u => M - ψ' u) ht.1
      ((continuousOn_const.add (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub
        (hψc.mono (Icc_subset_Icc_right ht.2)))
      (fun u hu => by
        have := hψ u ⟨hu.1, hu.2.trans_le ht.2⟩
        have h2 := ((hasDerivAt_id u).sub_const a |>.const_mul M |>.const_add (ψ a))
        refine (h2.sub this).congr_deriv ?_
        simp)
      (fun u hu => by have := hM u ⟨hu.1, hu.2.trans_le ht.2⟩; linarith)
    simp at this; linarith
  have := taylor_mono (g := fun u => φ a + (u - a) * ψ a + (u - a) ^ 2 / 2 * M - φ u)
    (g' := fun u => ψ a + M * (u - a) - ψ u) hab
    (by
      have : ContinuousOn (fun u : ℝ => φ a + (u - a) * ψ a + (u - a) ^ 2 / 2 * M) (Icc a b) := by
        fun_prop
      exact this.sub hφc)
    (fun u hu => by
      have hd := (((hasDerivAt_id u).sub_const a).mul_const (ψ a)).const_add (φ a)
      have hq := (((hasDerivAt_id u).sub_const a).pow 2).div_const 2 |>.mul_const M
      refine ((hd.add hq).sub (hφ u hu)).congr_deriv ?_
      simp; ring)
    (fun u hu => by have := h1 u (Ioo_subset_Icc_self hu); linarith)
  simp at this; linarith

theorem taylor_lower {φ ψ ψ' : ℝ → ℝ} {a b m : ℝ} (hab : a ≤ b)
    (hφc : ContinuousOn φ (Icc a b)) (hφ : ∀ t ∈ Ioo a b, HasDerivAt φ (ψ t) t)
    (hψc : ContinuousOn ψ (Icc a b)) (hψ : ∀ t ∈ Ioo a b, HasDerivAt ψ (ψ' t) t)
    (hm : ∀ t ∈ Ioo a b, m ≤ ψ' t) :
    φ a + (b - a) * ψ a + (b - a) ^ 2 / 2 * m ≤ φ b := by
  have := taylor_upper (φ := fun t => -φ t) (ψ := fun t => -ψ t) (ψ' := fun t => -ψ' t)
    (M := -m) hab hφc.neg (fun t ht => (hφ t ht).neg) hψc.neg (fun t ht => (hψ t ht).neg)
    (fun t ht => by have := hm t ht; linarith)
  linarith

end Goldbach1745928.V7.Sieve
