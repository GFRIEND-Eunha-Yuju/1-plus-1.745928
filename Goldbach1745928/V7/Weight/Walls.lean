import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Walls of piecewise-affine data

Generic regularity tools for the domains and caps of V7 §5:
* affine hyperplanes `{t | ∑ aᵢ tᵢ + c = 0}` (`a ≠ 0`) are Lebesgue-null;
* `if f < g then a else b` is continuous wherever `f ≠ g`;
* `x ≠ max a b`, `x ≠ min a b` reduce to the pieces.
-/

namespace Goldbach1745928.V7.Weight

open MeasureTheory Set Filter Topology

/-- Affine hyperplanes in `Fin n → ℝ` are null. -/
theorem volume_affine_eq_zero {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (ha : a ≠ 0) :
    volume {t : Fin n → ℝ | ∑ i, a i * t i + c = 0} = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, a i • LinearMap.proj i
  have hL : ∀ t, L t = ∑ i, a i * t i := fun t => by
    simp [L, LinearMap.sum_apply]
  rcases (Set.eq_empty_or_nonempty {t : Fin n → ℝ | ∑ i, a i * t i + c = 0}) with h | ⟨p, hp⟩
  · rw [h, measure_empty]
  let s : AffineSubspace ℝ (Fin n → ℝ) := AffineSubspace.mk' p (LinearMap.ker L)
  have hp' : ∑ i, a i * p i + c = 0 := hp
  have hs : (s : Set (Fin n → ℝ)) = {t | ∑ i, a i * t i + c = 0} := by
    ext x
    simp only [SetLike.mem_coe, s, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub,
      hL, Set.mem_ofPred_eq, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  have htop : s ≠ ⊤ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    intro htop
    have hmem : p + Pi.single i 1 ∈ s := by rw [htop]; exact AffineSubspace.mem_top _ _ _
    rw [← SetLike.mem_coe, hs] at hmem
    simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib] at hmem
    have h1 : ∑ j, a j * (Pi.single i (1 : ℝ) : Fin n → ℝ) j = a i := by
      simp [Pi.single_apply, mul_ite]
    rw [h1] at hmem
    exact hi (by simpa using (by linarith : a i = 0))
  rw [← hs]
  exact Measure.addHaar_affineSubspace volume s htop

/-- Two-variable form. -/
theorem volume_affine2_eq_zero (a0 a1 c : ℝ) (ha : a0 ≠ 0 ∨ a1 ≠ 0) :
    volume {t : Fin 2 → ℝ | a0 * t 0 + a1 * t 1 + c = 0} = 0 := by
  have h := volume_affine_eq_zero ![a0, a1] c (by
    intro h0
    rcases ha with ha | ha
    · exact ha (by simpa using congrFun h0 0)
    · exact ha (by simpa using congrFun h0 1))
  simpa [Fin.sum_univ_two] using h

/-- One-variable form. -/
theorem volume_coord1_eq_zero (c : ℝ) : volume {t : Fin 1 → ℝ | t 0 = c} = 0 := by
  have h := volume_affine_eq_zero ![1] (-c) (by
    intro h0
    simpa using congrFun h0 0)
  have he : {t : Fin 1 → ℝ | t 0 = c} = {t | ∑ i, (![1] : Fin 1 → ℝ) i * t i + -c = 0} := by
    ext t
    simp only [Set.mem_ofPred_eq, Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
    constructor <;> intro h <;> linarith
  rw [he]
  exact h

/-! ## Piecewise continuity -/

theorem continuousAt_ite_lt {X : Type*} [TopologicalSpace X] {f g a b : X → ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (ha : ContinuousAt a x)
    (hb : ContinuousAt b x) (hne : f x ≠ g x) :
    ContinuousAt (fun y => if f y < g y then a y else b y) x := by
  rcases hne.lt_or_gt with h | h
  · refine ha.congr ?_
    filter_upwards [hf.eventually_lt hg h] with y hy
    rw [if_pos hy]
  · refine hb.congr ?_
    filter_upwards [hg.eventually_lt hf h] with y hy
    rw [if_neg (not_lt.mpr hy.le)]

theorem continuousAt_ite_le {X : Type*} [TopologicalSpace X] {f g a b : X → ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (ha : ContinuousAt a x)
    (hb : ContinuousAt b x) (hne : f x ≠ g x) :
    ContinuousAt (fun y => if f y ≤ g y then a y else b y) x := by
  rcases hne.lt_or_gt with h | h
  · refine ha.congr ?_
    filter_upwards [hf.eventually_lt hg h] with y hy
    rw [if_pos hy.le]
  · refine hb.congr ?_
    filter_upwards [hg.eventually_lt hf h] with y hy
    rw [if_neg (not_le.mpr hy)]

theorem ne_max_of_ne {x a b : ℝ} (ha : x ≠ a) (hb : x ≠ b) : x ≠ max a b := by
  rcases max_choice a b with h | h <;> rw [h] <;> assumption

theorem ne_min_of_ne {x a b : ℝ} (ha : x ≠ a) (hb : x ≠ b) : x ≠ min a b := by
  rcases min_choice a b with h | h <;> rw [h] <;> assumption

end Goldbach1745928.V7.Weight
