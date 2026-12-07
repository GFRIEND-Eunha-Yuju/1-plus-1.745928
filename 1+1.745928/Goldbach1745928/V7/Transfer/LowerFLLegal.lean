import Goldbach1745928.V7.Transfer.Statement

/-!
# Monotonicity of `Factorable` under shrinking exponents

The conditions of `FactorBounds` are upper bounds with nonnegative coefficients in the
three group sums, so replacing every exponent by a smaller one preserves `Factorable δ`.
-/

namespace Goldbach1745928.V7.Transfer

open ModulusFactorization

theorem FactorBounds.mono_abc {δ aR u₀ a b c a' b' c' : ℝ} (h : FactorBounds δ aR u₀ a b c)
    (ha : a' ≤ a) (hb : b' ≤ b) (hc : c' ≤ c) : FactorBounds δ aR u₀ a' b' c' := by
  have hθ : (0 : ℝ) < theta := by unfold theta; norm_num
  have hθ' : theta < 5 / 2 := by unfold theta; norm_num
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  nlinarith

theorem forall₂_sum_le {l m : List ℝ} (h : List.Forall₂ (· ≤ ·) l m) : l.sum ≤ m.sum := by
  induction h with
  | nil => simp
  | cons hab _ ih => simp only [List.sum_cons]; linarith

/-- Shrinking exponents preserves factorability. -/
theorem factorable_mono {δ : ℝ} {ts ts' : List ℝ} (h : List.Forall₂ (· ≤ ·) ts' ts)
    (hf : Factorable δ ts) : Factorable δ ts' := by
  intro u hu1 hu2
  obtain ⟨a, b, c, hp, hb⟩ := hf u hu1 hu2
  have hcomp : (Relation.Comp (List.Forall₂ (· ≤ ·)) List.Perm) ts' (a ++ b ++ c) := ⟨ts, h, hp⟩
  rw [List.forall₂_comp_perm_eq_perm_comp_forall₂] at hcomp
  obtain ⟨m, hpm, hm⟩ := hcomp
  set ab := m.take (a ++ b).length
  set c' := m.drop (a ++ b).length
  have hab : List.Forall₂ (· ≤ ·) ab (a ++ b) := List.forall₂_take_append _ _ _ hm
  have hc : List.Forall₂ (· ≤ ·) c' c := List.forall₂_drop_append _ _ _ hm
  set a' := ab.take a.length
  set b' := ab.drop a.length
  have ha : List.Forall₂ (· ≤ ·) a' a := List.forall₂_take_append _ _ _ hab
  have hb' : List.Forall₂ (· ≤ ·) b' b := List.forall₂_drop_append _ _ _ hab
  refine ⟨a', b', c', ?_, FactorBounds.mono_abc hb (forall₂_sum_le ha) (forall₂_sum_le hb')
    (forall₂_sum_le hc)⟩
  rw [List.take_append_drop, List.take_append_drop]
  exact hpm

end Goldbach1745928.V7.Transfer
