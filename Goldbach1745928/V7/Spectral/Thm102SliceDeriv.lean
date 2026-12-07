import Goldbach1745928.V7.Spectral.Thm102Slice
import Goldbach1745928.V7.Spectral.CompDecay

/-!
# Spectral layer, Theorem 10.2: `c`-derivatives of the normalized slice (owner: yuju)

With `u c * v t = g ![c, t, y₂, y₃, y₄]` (`prod_slice`):
`|u^{(p)}(c)| · |v(t)| ≤ B(p·e₀) (c^{-p})^{1-ε₀}` for `c, t > 0` (`slice_c_deriv_bound`).
-/

noncomputable section

open Complex

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma path0_eq (t y₂ y₃ y₄ c : ℝ) :
    (![c, t, y₂, y₃, y₄] : Fin 5 → ℝ) = ![0, t, y₂, y₃, y₄] + c • Pi.single 0 1 := by
  funext i; fin_cases i <;> simp

lemma path0_hasDerivAt (t y₂ y₃ y₄ c : ℝ) :
    HasDerivAt (fun c : ℝ => (![c, t, y₂, y₃, y₄] : Fin 5 → ℝ)) (Pi.single 0 1) c := by
  have : (fun c : ℝ => (![c, t, y₂, y₃, y₄] : Fin 5 → ℝ)) =
      fun c => ![0, t, y₂, y₃, y₄] + c • Pi.single 0 1 := funext (path0_eq t y₂ y₃ y₄)
  rw [this]
  simpa using ((hasDerivAt_id c).smul_const (Pi.single 0 1 : Fin 5 → ℝ)).const_add
    (![0, t, y₂, y₃, y₄] : Fin 5 → ℝ)

lemma iteratedDeriv_slice0 {g : (Fin 5 → ℝ) → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (t y₂ y₃ y₄ : ℝ) (k : ℕ) :
    iteratedDeriv k (fun c : ℝ => g ![c, t, y₂, y₃, y₄]) =
      fun c => ((pd5 0)^[k] g) ![c, t, y₂, y₃, y₄] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    funext c
    rw [Function.iterate_succ_apply']
    have hd := (Compl.iter_contDiff hg 0 k).differentiable (by simp)
    exact (((hd _).hasFDerivAt).comp_hasDerivAt c (path0_hasDerivAt t y₂ y₃ y₄ c)).deriv

lemma mixedPartial_single0 (g : (Fin 5 → ℝ) → ℂ) (k : ℕ) :
    mixedPartial (Pi.single 0 k) g = (pd5 0)^[k] g := by
  simp [mixedPartial]

theorem slice_c_deriv_bound {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) {u v : ℝ → ℂ} {y₂ y₃ y₄ : ℝ} (h2 : 0 < y₂) (h3 : 0 < y₃)
    (h4 : 0 < y₄) (huv : ∀ c t, u c * v t = g ![c, t, y₂, y₃, y₄]) (p : ℕ)
    {c t : ℝ} (hc : 0 < c) (ht : 0 < t) :
    ‖iteratedDeriv p u c‖ * ‖v t‖ ≤ B (Pi.single 0 p) * (c ^ (-(p : ℝ))) ^ (1 - ε0) := by
  have e : iteratedDeriv p (fun c : ℝ => u c * v t) c = iteratedDeriv p u c * v t := by
    have : (fun c : ℝ => u c * v t) = v t • u := by funext c; simp [mul_comm]
    rw [this, iteratedDeriv_const_smul_field, smul_eq_mul, mul_comm]
  have e2 : iteratedDeriv p (fun c : ℝ => u c * v t) c =
      mixedPartial (Pi.single 0 p) g ![c, t, y₂, y₃, y₄] := by
    rw [show (fun c : ℝ => u c * v t) = fun c => g ![c, t, y₂, y₃, y₄] from funext (huv · t),
      iteratedDeriv_slice0 hg.1, mixedPartial_single0]
  rw [← norm_mul, ← e, e2]
  have hpos : ∀ i, 0 < (![c, t, y₂, y₃, y₄] : Fin 5 → ℝ) i := by
    intro i; fin_cases i <;> simp [hc, ht, h2, h3, h4]
  refine (hg.2.2.2 _ _ hpos).trans (le_of_eq ?_)
  congr 2
  rw [Fin.prod_univ_five]
  simp

end Thm102S

end Goldbach1745928.V7.Spectral
