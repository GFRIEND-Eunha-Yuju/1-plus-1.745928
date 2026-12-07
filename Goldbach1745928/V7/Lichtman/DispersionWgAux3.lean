import Goldbach1745928.V7.Lichtman.DispersionWgAux2

/-! # `LeafWgood`, auxiliary 3: Poisson summation for one generic tuple -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped FourierTransform

noncomputable section

open scoped Classical

/-- The progression sum `∑_m ψ₀(m/M) 1_{mn₁ ≡ a (ℓρ₁)} 1_{mn₂ ≡ a (ℓρ₂)}`. -/
def wgProg (a : ℤ) (M : ℝ) (ℓ ρ₁ ρ₂ n₁ n₂ : ℕ) : ℝ :=
  ∑ m ∈ mRange M, psi0 ((m : ℝ) / M) *
    ((if ((m * n₁ : ℕ) : ℤ) ≡ a [ZMOD ((ℓ * ρ₁ : ℕ) : ℤ)] then 1 else 0) *
      (if ((m * n₂ : ℕ) : ℤ) ≡ a [ZMOD ((ℓ * ρ₂ : ℕ) : ℤ)] then 1 else 0))

/-- The frequencies `1 ≤ |h| ≤ H` of one tuple (the summand of `dispE3`, times `M/K`). -/
def wgOsc (a : ℤ) (M H : ℝ) (ℓ ρ₁ ρ₂ n₁ n₂ : ℕ) : ℂ :=
  ∑ h ∈ hRange H, ((M / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) : ℝ) : ℂ) *
    (psiHat ((h : ℝ) * M / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ)) *
      eC ((a : ℝ) * h * (invMod (n₁ * ρ₂) (ℓ * ρ₁) : ℝ) / ((ℓ * ρ₁ : ℕ) : ℝ) +
        (a : ℝ) * h * (invMod (n₂ * ℓ * ρ₁) ρ₂ : ℝ) / ((ρ₂ : ℕ) : ℝ)))

theorem wg_mem_mRange {M : ℝ} (hM : 0 < M) (m : ℕ) (hm : scaledDyadicCutoff M m ≠ 0) :
    m ∈ mRange M := by
  have h := scaledDyadicCutoff_mem_Icc_of_ne_zero hM hm
  unfold mRange
  rw [Finset.mem_Icc]
  constructor
  · by_contra h0
    have : m = 0 := by omega
    subst this
    simp at h
    linarith [h.1]
  · exact Nat.le_floor h.2

theorem wg_phase (a : ℤ) (h : ℤ) {ℓ ρ₁ ρ₂ n₁ n₂ : ℕ} (hℓ : 0 < ℓ) (hρ₁ : 0 < ρ₁)
    (hρ₂ : 0 < ρ₂) :
    fourier h (((wgRes a ℓ ρ₁ ρ₂ n₁ n₂ : ℝ) / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) : ℝ) : UnitAddCircle) =
      eC ((a : ℝ) * h * (invMod (n₁ * ρ₂) (ℓ * ρ₁) : ℝ) / ((ℓ * ρ₁ : ℕ) : ℝ) +
        (a : ℝ) * h * (invMod (n₂ * ℓ * ρ₁) ρ₂ : ℝ) / ((ρ₂ : ℕ) : ℝ)) := by
  rw [fourier_coe_apply, eC]
  congr 1
  unfold wgRes
  have : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  have : (ρ₁ : ℂ) ≠ 0 := by exact_mod_cast hρ₁.ne'
  have : (ρ₂ : ℂ) ≠ 0 := by exact_mod_cast hρ₂.ne'
  push_cast
  field_simp

/-- **Poisson for one generic tuple**: progression sum = zero frequency + `1 ≤ |h| ≤ H` + tail. -/
theorem wg_poisson (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℤ) (M H : ℝ), 0 < M → 0 ≤ H →
    ∀ ℓ ρ₁ ρ₂ n₁ n₂ : ℕ, 0 < ℓ → 0 < ρ₁ → 0 < ρ₂ → ρ₂.Coprime (ℓ * ρ₁) →
      n₁ ≡ n₂ [MOD ℓ] → n₁.Coprime (ℓ * ρ₁) → n₂.Coprime ρ₂ →
      |wgProg a M ℓ ρ₁ ρ₂ n₁ n₂ - M * dyadicCutoffMass / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) -
          (wgOsc a M H ℓ ρ₁ ρ₂ n₁ n₂).re| ≤
        C / (1 + M / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) * H) ^ k := by
  obtain ⟨C, hC, htail⟩ := wg_tail_bound k
  refine ⟨C, hC, fun a M H hM hH ℓ ρ₁ ρ₂ n₁ n₂ hℓ hρ₁ hρ₂ h12 hn h1 h2 => ?_⟩
  set K := ℓ * ρ₁ * ρ₂ with hK_def
  have hK : 0 < K := by positivity
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  set b := wgRes a ℓ ρ₁ ρ₂ n₁ n₂ with hb_def
  set t := M / (K : ℝ) with ht_def
  have ht : 0 < t := div_pos hM hKR
  -- the progression sum as a lattice sum
  have hprog : wgProg a M ℓ ρ₁ ρ₂ n₁ n₂ =
      ∑ m ∈ mRange M, if Int.ModEq K (m : ℤ) b then scaledDyadicCutoff M m else 0 := by
    unfold wgProg
    apply Finset.sum_congr rfl
    intro m _
    have hc := wg_crt a hℓ hρ₁ hρ₂ h12 hn h1 h2 m
    rw [← hK_def, ← hb_def] at hc
    by_cases hm : Int.ModEq K (m : ℤ) b
    · obtain ⟨hm1, hm2⟩ := hc.mpr hm
      rw [if_pos hm, if_pos hm1, if_pos hm2]
      simp [psi0, scaledDyadicCutoff]
    · rw [if_neg hm]
      by_cases hm1 : ((m * n₁ : ℕ) : ℤ) ≡ a [ZMOD ((ℓ * ρ₁ : ℕ) : ℤ)]
      · have hm2 : ¬ ((m * n₂ : ℕ) : ℤ) ≡ a [ZMOD ((ℓ * ρ₂ : ℕ) : ℤ)] :=
          fun h => hm (hc.mp ⟨hm1, h⟩)
        rw [if_neg hm2]; ring
      · rw [if_neg hm1]; ring
  have hC1 := scaledDyadicCutoff_finset_progression_eq_tsum hM (mRange M)
    (wg_mem_mRange hM) hK b
  have hC2 := scaledDyadicCutoff_poisson_mainTerm hM hKR (b : ℝ)
  rw [dyadicPoissonRemainder_eq_truncation ht _ ⌊H⌋₊] at hC2
  -- the truncated remainder is `wgOsc`
  have hosc : (∑ h ∈ Finset.Icc (-(⌊H⌋₊ : ℤ)) ⌊H⌋₊,
      dyadicCutoffPoissonRemainder t ((b : ℝ) / K) h) = wgOsc a M H ℓ ρ₁ ρ₂ n₁ n₂ := by
    unfold wgOsc hRange
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro h _
    unfold dyadicCutoffPoissonRemainder
    by_cases h0 : h = 0
    · simp [h0]
    · rw [if_neg h0, if_pos h0, wg_phase a h hℓ hρ₁ hρ₂, Complex.real_smul, psiHat]
      rw [show t * (h : ℝ) = (h : ℝ) * M / (K : ℝ) by rw [ht_def]; ring]
      ring
  have hcast : ((wgProg a M ℓ ρ₁ ρ₂ n₁ n₂ : ℝ) : ℂ) =
      ∑ m ∈ mRange M, if Int.ModEq K (m : ℤ) b then (scaledDyadicCutoff M m : ℂ) else 0 := by
    rw [hprog]; push_cast; apply Finset.sum_congr rfl; intro m _; split_ifs <;> simp
  rw [← hC1, ← hcast, hosc] at hC2
  have hre := congrArg Complex.re hC2
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  have he : wgProg a M ℓ ρ₁ ρ₂ n₁ n₂ - M * dyadicCutoffMass / (K : ℝ) -
      (wgOsc a M H ℓ ρ₁ ρ₂ n₁ n₂).re = (∑' h : ℤ, dyadicPoissonTail t ((b : ℝ) / K) ⌊H⌋₊ h).re := by
    rw [dyadicCutoffMass]
    rw [show M * (𝓕 dyadicCutoffSchwartz 0).re / (K : ℝ) = M / K * (𝓕 dyadicCutoffSchwartz 0).re
      by ring]
    linarith
  rw [he]
  exact (Complex.abs_re_le_norm _).trans (htail t ht _ H hH)

end

end Goldbach1745928.V7.Lichtman
