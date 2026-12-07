import Goldbach1745928.V7.Spectral.Statements

/-!
# Lemma 5.1: product weights for Theorem 1.8

Mixed partial derivatives of `g(x) = ∏ⱼ Fⱼ(xⱼ)` on `ℝ⁵` (`mixedPartial_prodFun`).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real Goldbach1745928.V7.Spectral

noncomputable section

/-- `x ↦ ∏ⱼ Fⱼ(xⱼ)`. -/
def prodFun (F : Fin 5 → ℝ → ℂ) : (Fin 5 → ℝ) → ℂ := fun x => ∏ j, F j (x j)

theorem prodFun_contDiff {n : WithTop ℕ∞} {F : Fin 5 → ℝ → ℂ} (hF : ∀ j, ContDiff ℝ n (F j)) :
    ContDiff ℝ n (prodFun F) := by
  unfold prodFun
  exact contDiff_prod (fun j _ => (hF j).comp (contDiff_apply ℝ ℝ j))

theorem prodFun_differentiable {F : Fin 5 → ℝ → ℂ} (hF : ∀ j, ContDiff ℝ 1 (F j)) :
    Differentiable ℝ (prodFun F) :=
  (prodFun_contDiff hF).differentiable one_ne_zero

theorem pd5_prodFun {F : Fin 5 → ℝ → ℂ} (hF : ∀ j, ContDiff ℝ 1 (F j)) (i : Fin 5) :
    pd5 i (prodFun F) = prodFun (Function.update F i (deriv (F i))) := by
  funext x
  unfold pd5
  set v : Fin 5 → ℝ := Pi.single i 1
  have hg := (prodFun_differentiable hF x).hasFDerivAt
  have hγ : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h1 := hg.comp_hasDerivAt_of_eq (0 : ℝ) hγ (by simp)
  set P : ℂ := ∏ j ∈ univ.erase i, F j (x j)
  have hval : ∀ t : ℝ, prodFun F (x + t • v) = F i (x i + t) * P := by
    intro t
    unfold prodFun
    rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
    congr 1
    · simp [v]
    · refine Finset.prod_congr rfl (fun j hj => ?_)
      have : j ≠ i := Finset.ne_of_mem_erase hj
      simp [v, this]
  have h2 : HasDerivAt (fun t : ℝ => prodFun F (x + t • v)) (deriv (F i) (x i) * P) 0 := by
    simp_rw [hval]
    have h3 : HasDerivAt (fun t : ℝ => F i (x i + t)) (deriv (F i) (x i)) 0 := by
      have h4 : HasDerivAt (F i) (deriv (F i) (x i)) (x i + 0) := by
        rw [add_zero]; exact (((hF i).differentiable one_ne_zero) (x i)).hasDerivAt
      exact h4.comp_const_add (x i) (0 : ℝ)
    exact h3.mul_const P
  rw [h1.unique h2]
  unfold prodFun
  rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
  simp only [Function.update_self]
  congr 1
  refine Finset.prod_congr rfl (fun j hj => ?_)
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem iterate_pd5_prodFun {F : Fin 5 → ℝ → ℂ} (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) (i : Fin 5)
    (n : ℕ) :
    (pd5 i)^[n] (prodFun F) = prodFun (Function.update F i (deriv^[n] (F i))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pd5_prodFun]
    · congr 1
      funext j
      by_cases h : j = i
      · subst h; simp [Function.iterate_succ_apply']
      · simp [Function.update_of_ne h]
    · intro j
      by_cases h : j = i
      · subst h; simp only [Function.update_self]
        exact ((hF j).iterate_deriv n).of_le (by exact_mod_cast le_top)
      · simp only [Function.update_of_ne h]
        exact (hF j).of_le (by exact_mod_cast le_top)

theorem contDiff_update {F : Fin 5 → ℝ → ℂ} (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j)) (i : Fin 5) (n : ℕ) :
    ∀ j, ContDiff ℝ (⊤ : ℕ∞) (Function.update F i (deriv^[n] (F i)) j) := by
  intro j
  by_cases h : j = i
  · subst h; simp only [Function.update_self]; exact (hF j).iterate_deriv n
  · simp only [Function.update_of_ne h]; exact hF j

/-- **Mixed partials of a product weight.** -/
theorem mixedPartial_prodFun {F : Fin 5 → ℝ → ℂ} (hF : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (F j))
    (ν : Fin 5 → ℕ) :
    mixedPartial ν (prodFun F) = prodFun (fun j => deriv^[ν j] (F j)) := by
  unfold mixedPartial
  set F4 := Function.update F 4 (deriv^[ν 4] (F 4))
  have h4 := contDiff_update hF 4 (ν 4)
  set F3 := Function.update F4 3 (deriv^[ν 3] (F4 3))
  have h3 := contDiff_update h4 3 (ν 3)
  set F2 := Function.update F3 2 (deriv^[ν 2] (F3 2))
  have h2 := contDiff_update h3 2 (ν 2)
  set F1 := Function.update F2 1 (deriv^[ν 1] (F2 1))
  have h1 := contDiff_update h2 1 (ν 1)
  rw [iterate_pd5_prodFun hF 4, iterate_pd5_prodFun h4 3, iterate_pd5_prodFun h3 2,
    iterate_pd5_prodFun h2 1, iterate_pd5_prodFun h1 0]
  congr 1
  funext j
  fin_cases j <;> simp

end

end Goldbach1745928.V7.Lichtman
