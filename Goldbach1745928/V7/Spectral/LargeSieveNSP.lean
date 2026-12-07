import Mathlib

/-!
# Discrete non-stationary phase: generalized Abel summation (spec1, leaf L1)

For `E : ℤ → ℂ` and `f` vanishing outside `(a, b)`,
`∑_{m ∈ [a,b]} f m (E (m+1) - E m) = - ∑_{m ∈ [a,b]} (f m - f (m-1)) E m`.
With `E m = e(Ψ m)` and `f = F / (e(α) - 1)`, `α m = Ψ (m+1) - Ψ m`, this turns
`∑ F e(Ψ)` into `- ∑ ∇(F/(e(α)-1)) e(Ψ)`, the step of the non-stationary phase bound.
-/

namespace Goldbach1745928.V7.Spectral.NSP

open Finset

/-- Summation by parts on an integer box, `f` vanishing outside `(a, b)`. -/
theorem abel_box (f E : ℤ → ℂ) (a b : ℤ) (hab : a ≤ b)
    (hf : ∀ m, m ∉ Set.Ioo a b → f m = 0) :
    ∑ m ∈ Icc a b, f m * (E (m + 1) - E m) =
      -∑ m ∈ Icc a b, (f m - f (m - 1)) * E m := by
  have hshift : ∑ m ∈ Icc a b, f m * E (m + 1) =
      ∑ m ∈ Icc (a + 1) (b + 1), f (m - 1) * E m := by
    rw [← Finset.map_add_right_Icc a b 1, Finset.sum_map]
    simp [addRightEmbedding]
  have hfb : f b = 0 := hf b (by simp)
  have hfa : f (a - 1) = 0 := hf (a - 1) (by simp)
  have h1 : ∑ m ∈ Icc (a + 1) (b + 1), f (m - 1) * E m =
      ∑ m ∈ Icc a b, f (m - 1) * E m := by
    have e1 : ∑ m ∈ Icc (a + 1) (b + 1), f (m - 1) * E m =
        ∑ m ∈ Icc a (b + 1), f (m - 1) * E m := by
      rw [show Icc a (b + 1) = insert a (Icc (a + 1) (b + 1)) by
        ext x; simp; omega, Finset.sum_insert (by simp)]
      simp [hfa]
    have e2 : ∑ m ∈ Icc a (b + 1), f (m - 1) * E m =
        ∑ m ∈ Icc a b, f (m - 1) * E m := by
      rw [show Icc a (b + 1) = insert (b + 1) (Icc a b) by
        ext x; simp; omega, Finset.sum_insert (by simp)]
      simp [hfb]
    rw [e1, e2]
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, hshift, h1]
  ring

/-- One step of the generalized Abel transform: if `e(α m) ≠ 1` on the support then
`∑ F(m) E(m) = - ∑ (g m - g (m-1)) E m` with `g = F / (E(m+1)/E(m) - 1)`. Stated with a
nonvanishing `E` and the ratio `ρ m = E (m+1) / E m`. -/
theorem abel_step (F E : ℤ → ℂ) (a b : ℤ) (hab : a ≤ b)
    (hE : ∀ m, E m ≠ 0) (hρ : ∀ m ∈ Set.Ioo a b, E (m + 1) / E m ≠ 1)
    (hF : ∀ m, m ∉ Set.Ioo a b → F m = 0) :
    ∑ m ∈ Icc a b, F m * E m =
      -∑ m ∈ Icc a b, (F m / (E (m + 1) / E m - 1) -
        F (m - 1) / (E m / E (m - 1) - 1)) * E m := by
  set g : ℤ → ℂ := fun m => F m / (E (m + 1) / E m - 1)
  have hg : ∀ m, m ∉ Set.Ioo a b → g m = 0 := fun m hm => by simp [g, hF m hm]
  have key := abel_box g E a b hab hg
  have hl : ∀ m ∈ Icc a b, g m * (E (m + 1) - E m) = F m * E m := by
    intro m _
    by_cases hm : m ∈ Set.Ioo a b
    · have h1 : E (m + 1) / E m - 1 ≠ 0 := sub_ne_zero.mpr (hρ m hm)
      simp only [g]
      field_simp
      rw [div_sub_one (hE m)] at h1 ⊢
      field_simp
      rw [mul_assoc, mul_comm (E m), ← mul_assoc, mul_div_assoc, div_self (hE m), mul_one]
    · simp [g, hF m hm]
  rw [Finset.sum_congr rfl hl] at key
  simpa [g] using key

end Goldbach1745928.V7.Spectral.NSP
