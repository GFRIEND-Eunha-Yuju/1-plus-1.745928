import Goldbach1745928.V7.Spectral.Statements
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Spectral layer, Theorem 10.2: a dyadic smooth partition of unity in `x` (owner: yuju)

`ρ(x) = 1 - smoothTransition(x - 1)` is `1` for `x ≤ 1` and `0` for `x ≥ 2`;
`χ(x) = ρ(x/2) - ρ(x)` is smooth, supported in `[1, 4]`, and
`∑_{ℓ < L} χ(x / (Z₀ 2^ℓ)) = 1` for `2Z₀ ≤ x ≤ Z₀ 2^L` (telescoping).
Used to cut the Kuznetsov geometric side into test functions `x ↦ (x/Z)^{iν} χ(x/Z)` of
`BesselBumpClass` (support `[Z, 4Z] ⊆ [Z, 8Z]`).
-/

noncomputable section

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- `1` on `(-∞, 1]`, `0` on `[2, ∞)`. -/
def rho (x : ℝ) : ℝ := 1 - Real.smoothTransition (x - 1)

/-- Dyadic bump: `χ(x) = ρ(x/2) - ρ(x)`, supported in `[1, 4]`. -/
def chiP (x : ℝ) : ℝ := rho (x / 2) - rho x

lemma rho_of_le {x : ℝ} (h : x ≤ 1) : rho x = 1 := by
  simp [rho, Real.smoothTransition.zero_of_nonpos (by linarith : x - 1 ≤ 0)]

lemma rho_of_ge {x : ℝ} (h : 2 ≤ x) : rho x = 0 := by
  simp [rho, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x - 1)]

lemma rho_contDiff {n : ℕ∞} : ContDiff ℝ n rho :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

lemma chiP_contDiff {n : ℕ∞} : ContDiff ℝ n chiP :=
  (rho_contDiff.comp (contDiff_id.div_const 2)).sub rho_contDiff

lemma chiP_of_le {x : ℝ} (h : x ≤ 1) : chiP x = 0 := by
  simp [chiP, rho_of_le h, rho_of_le (by linarith : x / 2 ≤ 1)]

lemma chiP_of_ge {x : ℝ} (h : 4 ≤ x) : chiP x = 0 := by
  simp [chiP, rho_of_ge (by linarith : 2 ≤ x), rho_of_ge (by linarith : 2 ≤ x / 2)]

lemma support_chiP : Function.support chiP ⊆ Set.Icc 1 4 := by
  intro x hx
  by_contra h
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · exact hx (chiP_of_le h.le)
  · exact hx (chiP_of_ge h.le)

lemma hasCompactSupport_chiP : HasCompactSupport chiP :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc support_chiP

/-- Telescoping: the dyadic dilates of `χ` sum to `1` on `[2Z₀, Z₀ 2^L]`. -/
theorem sum_chiP {Z0 : ℝ} (hZ : 0 < Z0) (L : ℕ) {x : ℝ} (h1 : 2 * Z0 ≤ x)
    (h2 : x ≤ Z0 * 2 ^ L) :
    ∑ ℓ ∈ Finset.range L, chiP (x / (Z0 * 2 ^ ℓ)) = 1 := by
  have key : ∀ ℓ : ℕ, chiP (x / (Z0 * 2 ^ ℓ)) =
      rho (x / (Z0 * 2 ^ (ℓ + 1))) - rho (x / (Z0 * 2 ^ ℓ)) := by
    intro ℓ
    unfold chiP
    congr 2
    rw [pow_succ]; field_simp
  rw [Finset.sum_congr rfl (fun ℓ _ => key ℓ),
    Finset.sum_range_sub (fun ℓ => rho (x / (Z0 * 2 ^ ℓ)))]
  have hpos : 0 < Z0 * 2 ^ L := by positivity
  rw [rho_of_le ((div_le_one hpos).mpr h2), pow_zero, mul_one,
    rho_of_ge ((le_div_iff₀ hZ).mpr h1)]
  norm_num

/-- Uniform bounds for the derivatives of `χ`. -/
theorem chiP_deriv_bound (k : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |iteratedDeriv k chiP x| ≤ B := by
  have hc : Continuous (iteratedDeriv k chiP) :=
    ContDiff.continuous_iteratedDeriv' k chiP_contDiff
  have hs : HasCompactSupport (iteratedDeriv k chiP) := by
    clear hc
    induction k with
    | zero => simpa using hasCompactSupport_chiP
    | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hs
  exact ⟨max B 0, le_max_right _ _, fun x => by
    have := hB x; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)⟩

end Thm102S

end Goldbach1745928.V7.Spectral
