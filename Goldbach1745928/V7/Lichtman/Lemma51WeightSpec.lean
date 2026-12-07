import Goldbach1745928.V7.Lichtman.Lemma51Weight
import Goldbach1745928.V7.Lichtman.Lemma51Bump

/-!
# Lemma 5.1: the weight `g = bump(c) bump(d) plat(n) plat(r) plat(s)` satisfies `Thm18Weight`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real Goldbach1745928.V7.Spectral

noncomputable section

theorem iterate_deriv_ofReal {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (k : ℕ) :
    deriv^[k] (fun t => (φ t : ℂ)) = fun t => ((deriv^[k] φ t : ℝ) : ℂ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    funext t
    have hd : DifferentiableAt ℝ (deriv^[k] φ) t :=
      ((hφ.iterate_deriv k).differentiable (by simp)) t
    exact hd.hasDerivAt.ofReal_comp.deriv

/-- From `MBd` to the `(1-ε₀)`-bounds of Theorem 1.8, when `φ = 0` on `(-∞, τ)`. -/
theorem mBd_eps {φ : ℝ → ℝ} {M : ℕ → ℝ} (hM : MBd φ M) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hz : ∀ t, t < τ → φ t = 0) {ε0 : ℝ} (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1) (k : ℕ) {t : ℝ}
    (ht : 0 < t) :
    |deriv^[k] φ t| ≤ (M k / τ ^ k) * (t ^ (-(k : ℝ))) ^ (1 - ε0) := by
  rw [← iteratedDeriv_eq_iterate]
  by_cases htτ : t < τ
  · have hE : Set.EqOn φ (fun _ => (0 : ℝ)) (Set.Iio τ) := fun y hy => hz y hy
    rw [hE.iteratedDeriv_of_isOpen isOpen_Iio k htτ, iteratedDeriv_const]
    have hM0 : 0 ≤ M k := by
      have := (abs_nonneg _).trans (hM k 1 one_pos); simpa using this
    split_ifs <;> simp only [abs_zero] <;> positivity
  · push Not at htτ
    have hb := hM k t ht
    have hM0 : 0 ≤ M k / t ^ k := (abs_nonneg _).trans hb
    have hM0' : 0 ≤ M k := by
      have := mul_nonneg hM0 (le_of_lt (pow_pos ht k)); rwa [div_mul_cancel₀ _ (by positivity)] at this
    refine hb.trans ?_
    -- M/t^k = M t^{-k(1-ε0)} t^{-kε0} ≤ M t^{-k(1-ε0)} τ^{-k}
    have e1 : M k / t ^ k = M k * (t ^ (-(k : ℝ))) ^ (1 - ε0) * t ^ (-(k : ℝ) * ε0) := by
      rw [← Real.rpow_mul ht.le, mul_assoc, ← Real.rpow_add ht, div_eq_mul_inv]
      congr 1
      rw [show -(k : ℝ) * (1 - ε0) + -(k : ℝ) * ε0 = -(k : ℝ) by ring, Real.rpow_neg ht.le,
        Real.rpow_natCast]
    have e2 : t ^ (-(k : ℝ) * ε0) ≤ (τ ^ k)⁻¹ := by
      calc t ^ (-(k : ℝ) * ε0) ≤ τ ^ (-(k : ℝ) * ε0) :=
            Real.rpow_le_rpow_of_nonpos hτ htτ (by
              have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith)
        _ ≤ τ ^ (-(k : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hτ hτ1 (by
              have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; nlinarith)
        _ = (τ ^ k)⁻¹ := by rw [Real.rpow_neg hτ.le, Real.rpow_natCast]
    rw [e1, div_eq_mul_inv]
    have hp : 0 ≤ M k * (t ^ (-(k : ℝ))) ^ (1 - ε0) := by positivity
    calc M k * (t ^ (-(k : ℝ))) ^ (1 - ε0) * t ^ (-(k : ℝ) * ε0)
        ≤ M k * (t ^ (-(k : ℝ))) ^ (1 - ε0) * (τ ^ k)⁻¹ := mul_le_mul_of_nonneg_left e2 hp
      _ = _ := by ring

/-- The five one-variable factors. -/
def wShape (Tc Td Y Z W : ℝ) : Fin 5 → ℝ → ℝ := ![bumpT Tc, bumpT Td, plat Y, plat Z, plat W]

def wM : Fin 5 → ℕ → ℝ := ![bumpM, bumpM, platM, platM, platM]
def wTau : Fin 5 → ℝ := ![1, 1, 1 / 4, 1 / 4, 1 / 4]
def wLo (Tc Td : ℝ) : Fin 5 → ℝ := ![9 / 10 * Tc, 9 / 10 * Td, 1 / 4, 1 / 4, 1 / 4]
def wHi (Tc Td Y Z W : ℝ) : Fin 5 → ℝ := ![3 / 2 * Tc, 3 / 2 * Td, 2 * Y, 2 * Z, 2 * W]

/-- The weight used in Lemma 5.1. -/
def lWeight (Tc Td Y Z W : ℝ) : (Fin 5 → ℝ) → ℂ :=
  prodFun (fun j t => ((wShape Tc Td Y Z W j t : ℝ) : ℂ))

/-- Derivative constants of `lWeight` (independent of all scales). -/
def lB (ν : Fin 5 → ℕ) : ℝ := ∏ j, wM j (ν j) / wTau j ^ (ν j)

theorem wShape_facts {Tc Td Y Z W : ℝ} (hTc : 2 ≤ Tc) (hTd : 2 ≤ Td) (hY : 0 < Y) (hZ : 0 < Z)
    (hW : 0 < W) (j : Fin 5) :
    ContDiff ℝ (⊤ : ℕ∞) (wShape Tc Td Y Z W j) ∧ MBd (wShape Tc Td Y Z W j) (wM j) ∧
    0 < wTau j ∧ wTau j ≤ 1 ∧ (∀ t, t < wTau j → wShape Tc Td Y Z W j t = 0) ∧
    (∀ t, wShape Tc Td Y Z W j t ≠ 0 → wLo Tc Td j < t ∧ t < wHi Tc Td Y Z W j) := by
  have hb : ∀ T : ℝ, 2 ≤ T → ContDiff ℝ (⊤ : ℕ∞) (bumpT T) ∧ MBd (bumpT T) bumpM ∧
      (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (∀ t, t < 1 → bumpT T t = 0) ∧
      (∀ t, bumpT T t ≠ 0 → 9 / 10 * T < t ∧ t < 3 / 2 * T) := by
    intro T hT
    refine ⟨bumpT_contDiff T, bumpT_mBd (by linarith), one_pos, le_rfl,
      fun t ht => bumpT_eq_zero (by linarith) (Or.inl (by linarith)), fun t ht => ?_⟩
    by_contra h
    exact ht (bumpT_eq_zero (by linarith) (by
      rcases le_or_gt t (9 / 10 * T) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by by_contra h2; exact h ⟨h1, by linarith⟩)))
  have hp : ∀ Y : ℝ, 0 < Y → ContDiff ℝ (⊤ : ℕ∞) (plat Y) ∧ MBd (plat Y) platM ∧
      (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) ≤ 1 ∧ (∀ t, t < 1 / 4 → plat Y t = 0) ∧
      (∀ t, plat Y t ≠ 0 → 1 / 4 < t ∧ t < 2 * Y) := by
    intro Y hY
    refine ⟨plat_contDiff Y, plat_mBd hY, by norm_num, by norm_num,
      fun t ht => plat_eq_zero hY (Or.inl ht.le), fun t ht => ?_⟩
    by_contra h
    exact ht (plat_eq_zero hY (by
      rcases le_or_gt t (1 / 4) with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by by_contra h2; exact h ⟨h1, by linarith⟩)))
  fin_cases j
  · exact hb Tc hTc
  · exact hb Td hTd
  · exact hp Y hY
  · exact hp Z hZ
  · exact hp W hW

/-- **The weight of Lemma 5.1 satisfies the hypotheses of Theorem 1.8**, with `C = 4Tc/5`,
`D = 4Td/5` and the scale-independent constants `lB`. -/
theorem lWeight_spec {ε0 : ℝ} (hε0 : 0 < ε0) (hε1 : ε0 ≤ 1) {Tc Td Y Z W : ℝ} (hTc : 2 ≤ Tc)
    (hTd : 2 ≤ Td) (hY : 0 < Y) (hZ : 0 < Z) (hW : 0 < W) :
    Thm18Weight (4 / 5 * Tc) (4 / 5 * Td) ε0 lB (lWeight Tc Td Y Z W) := by
  have hf := wShape_facts hTc hTd hY hZ hW
  have hcd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (fun t => ((wShape Tc Td Y Z W j t : ℝ) : ℂ)) :=
    fun j => Complex.ofRealCLM.contDiff.comp (hf j).1
  set K : Set (Fin 5 → ℝ) := Set.pi Set.univ
    (fun j => Set.Icc (wLo Tc Td j) (wHi Tc Td Y Z W j))
  have hKc : IsCompact K := isCompact_univ_pi (fun j => isCompact_Icc)
  have hKcl : IsClosed K := isClosed_set_pi (fun j _ => isClosed_Icc)
  have hzero : ∀ x, x ∉ K → lWeight Tc Td Y Z W x = 0 := by
    intro x hx
    simp only [K, Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
    obtain ⟨j, hj⟩ := hx
    unfold lWeight prodFun
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    have : wShape Tc Td Y Z W j (x j) = 0 := by
      by_contra h
      have := (hf j).2.2.2.2.2 _ h
      exact hj ⟨this.1.le, this.2.le⟩
    simp only [this, Complex.ofReal_zero]
  have hts : tsupport (lWeight Tc Td Y Z W) ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hKcl
    by_contra h
    exact hx (hzero x h)
  refine ⟨prodFun_contDiff hcd, HasCompactSupport.intro' hKc hKcl hzero, ?_, ?_⟩
  · intro x hx
    have := hts hx
    simp only [K, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc] at this
    have h0 := this 0; have h1 := this 1; have h2 := this 2; have h3 := this 3
    have h4 := this 4
    simp only [wLo, wHi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 h4
    refine ⟨by linarith [h0.1], by linarith [h0.2], by linarith [h1.1], by linarith [h1.2],
      by linarith [h2.1], by linarith [h3.1], by linarith [h4.1]⟩
  · intro ν x hx
    unfold lWeight
    rw [mixedPartial_prodFun hcd]
    unfold prodFun lB
    simp only [iterate_deriv_ofReal (hf _).1]
    rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun i _ => by have := hx i; positivity),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨-, hM, hτ, hτ1, hz, -⟩ := hf j
    exact mBd_eps hM hτ hτ1 hz hε0 hε1 (ν j) (hx j)

end

end Goldbach1745928.V7.Lichtman
