import Goldbach1745928.V7.Spectral.Statements

/-!
# Spectral layer, Theorem 10.2: normalized splitting of a product weight (owner: yuju)

For a Theorem 1.8 weight `g = ∏ᵢ φᵢ(xᵢ)` (`IsProdWeight`), choose a point `x*` where `|g|`
is maximal.  Then `g(x) = u(x₀) v(x₁) w(x₂,x₃,x₄)` with `|w| ≤ 1` and `u ⊗ v` equal to the
two-dimensional slice `(c,t) ↦ g(c,t,x*₂,x*₃,x*₄)`.  So the `(c,t)`-part inherits the mixed
derivative bounds of `g` directly, and the `(n,r,s)`-part is absorbed into the coefficients
`b_{n,r,s}` without increasing their norm.  (Normalizing each factor separately would divide
by `sup|g|`, which is not uniform.)
-/

noncomputable section

open Complex

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

theorem prod_slice {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (hp : IsProdWeight g) :
    ∃ u v : ℝ → ℂ, ∃ w : ℝ → ℝ → ℝ → ℂ, ∃ y₂ y₃ y₄ : ℝ, 0 < y₂ ∧ 0 < y₃ ∧ 0 < y₄ ∧
      (∀ a b c, ‖w a b c‖ ≤ 1) ∧
      (∀ x, g x = u (x 0) * v (x 1) * w (x 2) (x 3) (x 4)) ∧
      (∀ c t, u c * v t = g ![c, t, y₂, y₃, y₄]) := by
  obtain ⟨φ, hφ⟩ := hp
  have hg5 : ∀ x, g x = φ 0 (x 0) * φ 1 (x 1) * φ 2 (x 2) * φ 3 (x 3) * φ 4 (x 4) := by
    intro x; rw [hφ, Fin.prod_univ_five]
  have hv5 : ∀ a0 a1 a2 a3 a4 : ℝ, g ![a0, a1, a2, a3, a4] =
      φ 0 a0 * φ 1 a1 * φ 2 a2 * φ 3 a3 * φ 4 a4 := fun _ _ _ _ _ => (hg5 _).trans rfl
  by_cases h0 : ∀ x, g x = 0
  · refine ⟨0, 0, 0, 1, 1, 1, one_pos, one_pos, one_pos, by simp, ?_, ?_⟩
    · intro x; simp [h0 x]
    · intro c t; simp [h0]
  push Not at h0
  obtain ⟨x0, hx0⟩ := h0
  have hcont : Continuous fun x => ‖g x‖ := hg.1.continuous.norm
  obtain ⟨xs, hxs⟩ := hcont.exists_forall_ge_of_hasCompactSupport hg.2.1.norm
  have hgxs : g xs ≠ 0 := by
    intro h; apply hx0; have := hxs x0; rw [h, norm_zero] at this
    exact norm_le_zero_iff.mp this
  have hmem : xs ∈ tsupport g := subset_tsupport _ hgxs
  obtain ⟨-, -, -, -, h2, h3, h4⟩ := hg.2.2.1 hmem
  set P := φ 2 (xs 2) * φ 3 (xs 3) * φ 4 (xs 4) with hP
  have hQ : φ 0 (xs 0) * φ 1 (xs 1) ≠ 0 := by
    intro h; apply hgxs; rw [hg5, h]; ring
  have hPne : P ≠ 0 := by
    intro h; apply hgxs; rw [hg5]; rw [hP] at h
    linear_combination (φ 0 (xs 0) * φ 1 (xs 1)) * h
  refine ⟨fun c => φ 0 c * P, φ 1, fun a b c => φ 2 a * φ 3 b * φ 4 c / P,
    xs 2, xs 3, xs 4, h2, h3, h4, ?_, ?_, ?_⟩
  · intro a b c
    have hle := hxs ![xs 0, xs 1, a, b, c]
    rw [hv5, hg5 xs] at hle
    have e1 : φ 0 (xs 0) * φ 1 (xs 1) * φ 2 a * φ 3 b * φ 4 c =
        (φ 0 (xs 0) * φ 1 (xs 1)) * (φ 2 a * φ 3 b * φ 4 c) := by ring
    have e2 : φ 0 (xs 0) * φ 1 (xs 1) * φ 2 (xs 2) * φ 3 (xs 3) * φ 4 (xs 4) =
        (φ 0 (xs 0) * φ 1 (xs 1)) * P := by rw [hP]; ring
    rw [e1, e2] at hle
    rw [norm_mul (φ 0 (xs 0) * φ 1 (xs 1)), norm_mul (φ 0 (xs 0) * φ 1 (xs 1))] at hle
    have hQp : 0 < ‖φ 0 (xs 0) * φ 1 (xs 1)‖ := norm_pos_iff.mpr hQ
    have := le_of_mul_le_mul_left hle hQp
    rw [norm_div, div_le_one (norm_pos_iff.mpr hPne)]
    exact this
  · intro x; rw [hg5]; field_simp
  · intro c t
    rw [hv5, hP]
    ring

end Thm102S

end Goldbach1745928.V7.Spectral
