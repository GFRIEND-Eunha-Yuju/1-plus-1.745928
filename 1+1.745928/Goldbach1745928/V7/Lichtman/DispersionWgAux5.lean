import Goldbach1745928.V7.Lichtman.DispersionWgAux4

/-! # `LeafWgood`, auxiliary 5: the oscillating parts add up to `M·E₂` -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

theorem wg_pos_of_mem_dyadic {N : ℝ} {n : ℕ} (h : n ∈ dyadic N) : 0 < n := by
  unfold dyadic at h
  exact (Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp h).1

theorem goodK_iff (a : ℤ) (N Cl x : ℝ) (q e f s₁ r₁ s₂ r₂ n₁ n₂ : ℕ) :
    goodK a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) n₁ n₂ ↔
      ((s₁ * r₁).Coprime (a.natAbs * (s₂ * r₂)) ∧
        (s₂ * r₂).Coprime (a.natAbs * q * (e * f) * (s₁ * r₁))) ∧
      (n₁ ≡ n₂ [MOD q * (e * f)] ∧ n₁.Coprime (n₂ * q * (e * f) * (s₁ * r₁)) ∧
        n₂.Coprime (n₁ * q * (e * f) * (s₂ * r₂)) ∧
        N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂|) := by
  simp only [goodK, mul_assoc]
  tauto

/-- One tuple of `M·E₂`. -/
theorem wg_E2_term (α : ℕ → ℝ) (lam : ℝ) (a : ℤ) (N M H Cl x : ℝ) (q e f s₁ r₁ s₂ r₂ : ℕ)
    (hq : 0 < q) (he : 0 < e) (hf : 0 < f) (hs₁ : 0 < s₁) (hr₁ : 0 < r₁) (hs₂ : 0 < s₂)
    (hr₂ : 0 < r₂) :
    ((M : ℝ) : ℂ) * (1 / ((e * f : ℕ) : ℂ)) *
      (if (s₁ * r₁).Coprime (a.natAbs * (s₂ * r₂)) ∧
          (s₂ * r₂).Coprime (a.natAbs * q * (e * f) * (s₁ * r₁)) then
        ((lam : ℝ) : ℂ) / ((q * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℂ) *
          ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
            if n₁ ≡ n₂ [MOD q * (e * f)] ∧ n₁.Coprime (n₂ * q * (e * f) * (s₁ * r₁)) ∧
                n₂.Coprime (n₁ * q * (e * f) * (s₂ * r₂)) ∧
                N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂| then
              ((α n₁ * α n₂ : ℝ) : ℂ) *
                ∑ h ∈ hRange H,
                  psiHat ((h : ℝ) * M / ((q * (e * f) * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℝ)) *
                    eC ((a : ℝ) * h * (invMod (n₁ * (s₂ * r₂)) (q * (e * f) * (s₁ * r₁)) : ℝ) /
                          ((q * (e * f) * (s₁ * r₁) : ℕ) : ℝ) +
                        (a : ℝ) * h * (invMod (n₂ * q * (e * f) * (s₁ * r₁)) (s₂ * r₂) : ℝ) /
                          ((s₂ * r₂ : ℕ) : ℝ))
            else 0
      else 0) =
    ((lam : ℝ) : ℂ) * ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, ((α n₁ * α n₂ : ℝ) : ℂ) *
      (if goodK a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) n₁ n₂ then
        wgOsc a M H (q * (e * f)) (s₁ * r₁) (s₂ * r₂) n₁ n₂ else 0) := by
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hf' : (f : ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  have hs₁' : (s₁ : ℂ) ≠ 0 := by exact_mod_cast hs₁.ne'
  have hr₁' : (r₁ : ℂ) ≠ 0 := by exact_mod_cast hr₁.ne'
  have hs₂' : (s₂ : ℂ) ≠ 0 := by exact_mod_cast hs₂.ne'
  have hr₂' : (r₂ : ℂ) ≠ 0 := by exact_mod_cast hr₂.ne'
  by_cases hρ : (s₁ * r₁).Coprime (a.natAbs * (s₂ * r₂)) ∧
      (s₂ * r₂).Coprime (a.natAbs * q * (e * f) * (s₁ * r₁))
  · rw [if_pos hρ]
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun n₁ _ => sum_congr rfl fun n₂ _ => ?_
    by_cases hn : n₁ ≡ n₂ [MOD q * (e * f)] ∧ n₁.Coprime (n₂ * q * (e * f) * (s₁ * r₁)) ∧
        n₂.Coprime (n₁ * q * (e * f) * (s₂ * r₂)) ∧ N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂|
    · rw [if_pos hn, if_pos ((goodK_iff a N Cl x q e f s₁ r₁ s₂ r₂ n₁ n₂).mpr ⟨hρ, hn⟩)]
      unfold wgOsc
      have hassoc : n₂ * q * (e * f) * (s₁ * r₁) = n₂ * (q * (e * f)) * (s₁ * r₁) := by ring
      rw [hassoc]
      simp only [Finset.mul_sum]
      refine sum_congr rfl fun h _ => ?_
      push_cast
      field_simp
    · rw [if_neg hn, if_neg (fun h => hn ((goodK_iff a N Cl x q e f s₁ r₁ s₂ r₂ n₁ n₂).mp h).2)]
      simp
  · rw [if_neg hρ, mul_zero]
    symm
    apply mul_eq_zero_of_right
    apply sum_eq_zero; intro n₁ _
    apply sum_eq_zero; intro n₂ _
    rw [if_neg (fun h => hρ ((goodK_iff a N Cl x q e f s₁ r₁ s₂ r₂ n₁ n₂).mp h).1), mul_zero]

/-- `M·E₂` as a tuple sum. -/
theorem wg_E2_eq (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R H Cl x : ℝ) :
    ((M : ℝ) : ℂ) * dispE2 α c c' a N M Q E F S R H Cl x =
      ∑ q ∈ qSetA a Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
        ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
          ((c e s₁ * c' f r₁ * (c e s₂ * c' f r₂) : ℝ) : ℂ) *
            ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N, ((α n₁ * α n₂ : ℝ) : ℂ) *
              (if goodK a N Cl x (q * (e * f)) (s₁ * r₁) (s₂ * r₂) n₁ n₂ then
                wgOsc a M H (q * (e * f)) (s₁ * r₁) (s₂ * r₂) n₁ n₂ else 0) := by
  unfold dispE2 dispE3
  rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun e he => ?_
  rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun f hf => ?_
  rw [← mul_assoc, Finset.mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [Finset.mul_sum]; refine sum_congr rfl fun s₁ hs₁ => ?_
  rw [Finset.mul_sum]; refine sum_congr rfl fun r₁ hr₁ => ?_
  rw [Finset.mul_sum]; refine sum_congr rfl fun s₂ hs₂ => ?_
  rw [Finset.mul_sum]; refine sum_congr rfl fun r₂ hr₂ => ?_
  have h := wg_E2_term α (c e s₁ * c' f r₁ * (c e s₂ * c' f r₂)) a N M H Cl x q e f s₁ r₁ s₂ r₂
    (wg_pos_of_mem_dyadic (Finset.mem_filter.mp hq).1) (wg_pos_of_mem_dyadic he)
    (wg_pos_of_mem_dyadic hf) (wg_pos_of_mem_dyadic hs₁) (wg_pos_of_mem_dyadic hr₁)
    (wg_pos_of_mem_dyadic hs₂) (wg_pos_of_mem_dyadic hr₂)
  rw [show c e s₁ * c' f r₁ * c e s₂ * c' f r₂ = c e s₁ * c' f r₁ * (c e s₂ * c' f r₂) by ring]
  exact h

-- PLACEHOLDER_WG5

end

end Goldbach1745928.V7.Lichtman
