import Mathlib

/-!
# Symbol classes for the discrete non-stationary phase bound (spec1, leaf L3)

`SymOn J U S D f`: `f : ℝ → ℂ` is `C^J` on the open set `U` and its derivatives satisfy
`‖f^{(j)}(x)‖ ≤ S D^j` on `U` for `j ≤ J`. Typical use: `D ≍ 1/N` (amplitudes living on scale `N`).
-/

namespace Goldbach1745928.V7.Spectral.NSP

open Finset

/-- Symbol class of order `J` on `U` with size `S` and derivative scale `D`. -/
def SymOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (J : ℕ) (U : Set ℝ) (S D : ℝ) (f : ℝ → F) : Prop :=
  ContDiffOn ℝ J f U ∧ ∀ x ∈ U, ∀ j ≤ J, ‖iteratedDerivWithin j f U x‖ ≤ S * D ^ j

theorem SymOn.mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : ℕ} {U : Set ℝ} {S D S' D' : ℝ} {f : ℝ → F} (h : SymOn J U S D f)
    (hD : 0 ≤ D) (hS : S ≤ S') (hDD : D ≤ D') : SymOn J U S' D' f := by
  refine ⟨h.1, fun x hx j hj => (h.2 x hx j hj).trans ?_⟩
  have hS0 : 0 ≤ S := (norm_nonneg _).trans ((h.2 x hx 0 (Nat.zero_le _)).trans (by simp))
  exact mul_le_mul hS (pow_le_pow_left₀ hD hDD j) (pow_nonneg hD j) (hS0.trans hS)

theorem SymOn.mul {J : ℕ} {U : Set ℝ} (hU : IsOpen U) {S₁ S₂ D : ℝ}
    {f g : ℝ → ℂ} (hf : SymOn J U S₁ D f) (hg : SymOn J U S₂ D g) :
    SymOn J U (S₁ * S₂) (2 * D) (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun x hx j hj => ?_⟩
  have hu : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  have key := norm_iteratedFDerivWithin_mul_le hf.1 hg.1 hu hx (n := j) (by exact_mod_cast hj)
  simp only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at key
  refine key.trans ?_
  calc ∑ i ∈ range (j + 1), (j.choose i : ℝ) * ‖iteratedDerivWithin i f U x‖ *
          ‖iteratedDerivWithin (j - i) g U x‖
      ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) * (S₁ * D ^ i) * (S₂ * D ^ (j - i)) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.2 x hx i (hi'.trans hj))
          (Nat.cast_nonneg _)) (hg.2 x hx (j - i) ((Nat.sub_le j i).trans hj)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) ((norm_nonneg _).trans (hf.2 x hx i (hi'.trans hj))))
    _ = ∑ i ∈ range (j + 1), (j.choose i : ℝ) * (S₁ * S₂ * D ^ j) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [show D ^ j = D ^ i * D ^ (j - i) by rw [← pow_add, Nat.add_sub_cancel' hi']]
        ring
    _ = S₁ * S₂ * (2 * D) ^ j := by
        have h2 : ∑ i ∈ range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [← Finset.sum_mul, h2, mul_pow]; ring

/-- Composition with an outer function whose derivatives up to order `J` are bounded by `C`
on a set containing the range of `f` (Mathlib's Faà di Bruno bound). -/
theorem SymOn.comp {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {J : ℕ} {U : Set ℝ} (hU : IsOpen U) {S D C : ℝ} (hD : 0 ≤ D)
    {f : ℝ → F} (hf : SymOn J U S D f) {t : Set F} (ht : UniqueDiffOn ℝ t)
    (hft : Set.MapsTo f U t) {g : F → G} (hg : ContDiffOn ℝ J g t)
    (hC : ∀ y ∈ t, ∀ i ≤ J, ‖iteratedFDerivWithin ℝ i g t y‖ ≤ C) :
    SymOn J U (J.factorial * C) (max 1 S * D) (fun x => g (f x)) := by
  refine ⟨hg.comp hf.1 hft, fun x hx j hj => ?_⟩
  have hu : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  have hS1 : (1 : ℝ) ≤ max 1 S := le_max_left _ _
  have key := norm_iteratedFDerivWithin_comp_le (n := j) (x := x) (hg.of_le le_rfl)
    (hf.1.of_le le_rfl) (by exact_mod_cast hj) ht hu hft hx (C := C) (D := max 1 S * D)
    (fun i hi => hC (f x) (hft hx) i (hi.trans hj)) (fun i hi1 hij => by
      rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
      refine (hf.2 x hx i (hij.trans hj)).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hD i)
      calc S ≤ max 1 S := le_max_right _ _
        _ = max 1 S ^ 1 := (pow_one _).symm
        _ ≤ max 1 S ^ i := pow_le_pow_right₀ hS1 hi1)
  rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  refine key.trans ?_
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (f x) (hft hx) 0 (Nat.zero_le _))
  have hD0 : 0 ≤ max 1 S * D := mul_nonneg (zero_le_one.trans hS1) hD
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hC0) (pow_nonneg hD0 j)
  exact_mod_cast Nat.factorial_le hj

lemma iterate_deriv_comp_sub_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : ℝ → F) (c : ℝ) (j : ℕ) :
    deriv^[j] (fun z => G (z - c)) = fun x => deriv^[j] G (x - c) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext x
    exact deriv_comp_sub_const (f := deriv^[j] G) c x

/-- On an open set, a `C^{J+1}` function has differentiable `j`-th derivative (`j ≤ J`)
in the sense of `deriv^[j]`, with derivative `deriv^[j+1]`. -/
lemma differentiableAt_iterate_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : ℕ} {U : Set ℝ} (hU : IsOpen U) {G : ℝ → F} (hG : ContDiffOn ℝ (J + 1 : ℕ) G U)
    {j : ℕ} (hj : j ≤ J) {y : ℝ} (hy : y ∈ U) : DifferentiableAt ℝ (deriv^[j] G) y := by
  have hd := (hG.differentiableOn_iteratedDerivWithin (m := j)
    (by exact_mod_cast Nat.lt_succ_of_le hj) hU.uniqueDiffOn) y hy
  have hda := hd.differentiableAt (hU.mem_nhds hy)
  refine hda.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hy] with z hz
  exact (iteratedDerivWithin_of_isOpen_eq_iterate hU hz).symm

/-- Unit shift difference: `x ↦ G x - G (x - 1)` gains one factor `D` and loses one order. -/
theorem SymOn.diff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : ℕ} {lo hi S D : ℝ} {G : ℝ → F} (hG : SymOn (J + 1) (Set.Ioo lo hi) S D G) :
    SymOn J (Set.Ioo (lo + 1) hi) (S * D) D (fun x => G x - G (x - 1)) := by
  have hU : IsOpen (Set.Ioo lo hi) := isOpen_Ioo
  have hU' : IsOpen (Set.Ioo (lo + 1) hi) := isOpen_Ioo
  have hsub : Set.Ioo (lo + 1) hi ⊆ Set.Ioo lo hi := fun x hx => ⟨by linarith [hx.1], hx.2⟩
  have hmaps : Set.MapsTo (fun x => x - 1) (Set.Ioo (lo + 1) hi) (Set.Ioo lo hi) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hc1 : ContDiffOn ℝ J G (Set.Ioo (lo + 1) hi) :=
    (hG.1.of_le (by exact_mod_cast Nat.le_succ J)).mono hsub
  have hc2 : ContDiffOn ℝ J (fun x => G (x - 1)) (Set.Ioo (lo + 1) hi) :=
    ((hG.1.of_le (by exact_mod_cast Nat.le_succ J)).comp
      ((contDiff_id.sub contDiff_const).contDiffOn) hmaps)
  refine ⟨hc1.sub hc2, fun x hx j hj => ?_⟩
  rw [iteratedDerivWithin_of_isOpen_eq_iterate hU' hx]
  have hsplit : deriv^[j] (fun x => G x - G (x - 1)) x =
      deriv^[j] G x - deriv^[j] G (x - 1) := by
    have h1 := iteratedDerivWithin_sub (n := j) hx hU'.uniqueDiffOn
      ((hc1.of_le (by exact_mod_cast hj)) x hx) ((hc2.of_le (by exact_mod_cast hj)) x hx)
    rw [iteratedDerivWithin_of_isOpen_eq_iterate hU' hx,
      iteratedDerivWithin_of_isOpen_eq_iterate hU' hx,
      iteratedDerivWithin_of_isOpen_eq_iterate hU' hx, iterate_deriv_comp_sub_const] at h1
    exact h1
  rw [hsplit]
  have hseg : Set.Icc (x - 1) x ⊆ Set.Ioo lo hi := fun y hy =>
    ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  have hmv := (convex_Icc (x - 1) x).norm_image_sub_le_of_norm_deriv_le
    (f := deriv^[j] G) (C := S * D ^ (j + 1))
    (fun y hy => differentiableAt_iterate_deriv hU hG.1 hj (hseg hy))
    (fun y hy => by
      have hb := hG.2 y (hseg hy) (j + 1) (by omega)
      rw [iteratedDerivWithin_of_isOpen_eq_iterate hU (hseg hy),
        Function.iterate_succ_apply'] at hb
      exact hb)
    (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith))
  rw [show x - (x - 1) = (1 : ℝ) by ring, norm_one, mul_one] at hmv
  calc ‖deriv^[j] G x - deriv^[j] G (x - 1)‖ ≤ S * D ^ (j + 1) := hmv
    _ = S * D * D ^ j := by ring

end Goldbach1745928.V7.Spectral.NSP
