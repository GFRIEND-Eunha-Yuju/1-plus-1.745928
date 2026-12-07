import Goldbach1745928.V7.Lichtman.DispersionWgAux3
import Goldbach1745928.V7.Lichtman.DispersionWmAux1

/-! # `LeafWgood`, H1 (from sinb2 draft WgAux4): the diagonal `mnᵢ = a` and the pointwise error of one tuple -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

/-- The `m`-sum of the generic kernel for one tuple. -/
def wghG (a : ℤ) (N Cl x M : ℝ) (ℓ ρ₁ ρ₂ n₁ n₂ : ℕ) : ℝ :=
  ∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * ΦWG a N Cl x ℓ ρ₁ ρ₂ m n₁ n₂

/-- The diagonal majorant `1_{n₂ ≡ n₁ (ℓρ₂), n₂ ≠ n₁} + 1_{n₁ ≡ n₂ (ℓρ₁), n₁ ≠ n₂}`. -/
def wghD (ℓ ρ₁ ρ₂ n₁ n₂ : ℕ) : ℝ :=
  (if n₂ ≡ n₁ [MOD ℓ * ρ₂] ∧ n₂ ≠ n₁ then 1 else 0) +
    (if n₁ ≡ n₂ [MOD ℓ * ρ₁] ∧ n₁ ≠ n₂ then 1 else 0)

theorem wgh_sum_eq_le_one (M : ℝ) (a : ℤ) {n : ℕ} (hn : 0 < n) (P : ℕ → Prop) [DecidablePred P] :
    ∑ m ∈ mRange M, (if ((m * n : ℕ) : ℤ) = a ∧ P m then (1 : ℝ) else 0) ≤ 1 := by
  rw [← Finset.sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  have : ((mRange M).filter (fun m => ((m * n : ℕ) : ℤ) = a ∧ P m)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro m hm m' hm'
    simp only [mem_filter] at hm hm'
    have h : m * n = m' * n := by exact_mod_cast hm.2.1.trans hm'.2.1.symm
    exact Nat.eq_of_mul_eq_mul_right hn h
  exact_mod_cast this

theorem wgh_diag_modEq {a : ℤ} {m n₁ n₂ K : ℕ} (hK : K.Coprime a.natAbs)
    (h1 : ((m * n₁ : ℕ) : ℤ) = a) (h2 : ((m * n₂ : ℕ) : ℤ) ≡ a [ZMOD (K : ℤ)]) :
    n₂ ≡ n₁ [MOD K] := by
  have hm : m ∣ a.natAbs := by
    rw [← h1, Int.natAbs_natCast]
    exact dvd_mul_right m n₁
  have hc : K.Coprime m := Nat.Coprime.coprime_dvd_right hm hK
  rw [← h1] at h2
  have h3 : (K : ℤ) ∣ (m : ℤ) * ((n₁ : ℤ) - n₂) := by
    have := Int.ModEq.dvd h2
    push_cast at this
    rw [mul_sub]; exact this
  have h4 : (K : ℤ) ∣ (n₁ : ℤ) - n₂ :=
    (Nat.isCoprime_iff_coprime.mpr hc).dvd_of_dvd_mul_left h3
  exact Nat.modEq_iff_dvd.mpr h4

/-- One side of the diagonal. -/
theorem wgh_diag_side (a : ℤ) (M : ℝ) {K n₁ n₂ : ℕ} (hn₁ : 0 < n₁)
    (hK : K.Coprime a.natAbs) (hne : n₁ ≠ n₂) :
    ∑ m ∈ mRange M, (if ((m * n₁ : ℕ) : ℤ) = a ∧
        ((m * n₂ : ℕ) : ℤ) ≡ a [ZMOD ((K : ℕ) : ℤ)] then (1 : ℝ) else 0) ≤
      (if n₂ ≡ n₁ [MOD K] ∧ n₂ ≠ n₁ then 1 else 0) := by
  by_cases hc : n₂ ≡ n₁ [MOD K] ∧ n₂ ≠ n₁
  · rw [if_pos hc]
    exact wgh_sum_eq_le_one M a hn₁ _
  · rw [if_neg hc]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro m _
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hc ⟨wgh_diag_modEq hK h1 h2, fun h => hne h.symm⟩

/-- Per `m`: `0 ≤ ψ 1_{c₁}1_{c₂} - ψ·indK·indK ≤ 1_{e₁ ∧ c₂} + 1_{e₂ ∧ c₁}`. -/
theorem wgh_diag_pt (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e₁ e₂ c₁ c₂ : Prop) [Decidable e₁] [Decidable e₂] [Decidable c₁]
    [Decidable c₂] :
    0 ≤ p * ((if c₁ then (1 : ℝ) else 0) * (if c₂ then 1 else 0)) -
        p * ((if e₁ then 0 else if c₁ then (1 : ℝ) else 0) *
          (if e₂ then 0 else if c₂ then (1 : ℝ) else 0)) ∧
    p * ((if c₁ then (1 : ℝ) else 0) * (if c₂ then 1 else 0)) -
        p * ((if e₁ then 0 else if c₁ then (1 : ℝ) else 0) *
          (if e₂ then 0 else if c₂ then (1 : ℝ) else 0)) ≤
      (if e₁ ∧ c₂ then 1 else 0) + (if e₂ ∧ c₁ then 1 else 0) := by
  by_cases h1 : e₁ <;> by_cases h2 : e₂ <;> by_cases h3 : c₁ <;> by_cases h4 : c₂ <;>
    simp [h1, h2, h3, h4] <;> constructor <;> linarith

theorem wgh_good_facts {a : ℤ} {N Cl x : ℝ} {ℓ ρ₁ ρ₂ n₁ n₂ : ℕ}
    (hg : goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂) (hn₁ : 1 < n₁) (hℓa : ℓ.Coprime a.natAbs) :
    ρ₂.Coprime (ℓ * ρ₁) ∧ n₁ ≡ n₂ [MOD ℓ] ∧ n₁.Coprime (ℓ * ρ₁) ∧ n₂.Coprime ρ₂ ∧
      (ℓ * ρ₁).Coprime a.natAbs ∧ (ℓ * ρ₂).Coprime a.natAbs ∧ n₁ ≠ n₂ := by
  obtain ⟨h1, h2, h3, h4, h5, _⟩ := hg
  refine ⟨Nat.Coprime.coprime_dvd_right ⟨a.natAbs, by ring⟩ h2, h3,
    Nat.Coprime.coprime_dvd_right ⟨n₂, by ring⟩ h4,
    Nat.Coprime.coprime_dvd_right ⟨n₁ * ℓ, by ring⟩ h5,
    Nat.Coprime.mul_left hℓa (h1.coprime_dvd_right (dvd_mul_right _ _)),
    Nat.Coprime.mul_left hℓa (h2.coprime_dvd_right ⟨ℓ * ρ₁, by ring⟩), ?_⟩
  rintro rfl
  have : n₁.Coprime n₁ := h4.coprime_dvd_right ⟨ℓ * ρ₁, by ring⟩
  rw [Nat.coprime_self] at this
  omega

/-- **Pointwise error of one tuple**: `|G - Y - Re O| ≤ tail + diagonal`. -/
theorem wgh_point (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : ℤ) (N Cl x M H : ℝ), 0 < M → 0 ≤ H →
    ∀ ℓ ρ₁ ρ₂ n₁ n₂ : ℕ, 0 < ℓ → 0 < ρ₁ → 0 < ρ₂ → 1 < n₁ → 1 < n₂ →
      ℓ.Coprime a.natAbs →
      |wghG a N Cl x M ℓ ρ₁ ρ₂ n₁ n₂ -
          (if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then
            M * dyadicCutoffMass / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) else 0) -
          (if goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂ then wgOsc a M H ℓ ρ₁ ρ₂ n₁ n₂ else 0).re| ≤
        C / (1 + M / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) * H) ^ k + wghD ℓ ρ₁ ρ₂ n₁ n₂ := by
  obtain ⟨C, hC, hP⟩ := wg_poisson k
  refine ⟨C, hC, fun a N Cl x M H hM hH ℓ ρ₁ ρ₂ n₁ n₂ hℓ hρ₁ hρ₂ hn₁ hn₂ hℓa => ?_⟩
  have hpos : 0 ≤ C / (1 + M / ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) * H) ^ k := by positivity
  have hD : 0 ≤ wghD ℓ ρ₁ ρ₂ n₁ n₂ := by unfold wghD; split_ifs <;> norm_num
  by_cases hg : goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂
  · obtain ⟨h12, hn, h1, h2, hK₁, hK₂, hne⟩ := wgh_good_facts hg hn₁ hℓa
    rw [if_pos hg, if_pos hg]
    have hp := hP a M H hM hH ℓ ρ₁ ρ₂ n₁ n₂ hℓ hρ₁ hρ₂ h12 hn h1 h2
    have hpt := fun m : ℕ => wgh_diag_pt (psi0 ((m : ℝ) / M)) (psi0_nonneg _)
      (dyadicCutoff_le_one _) (((m * n₁ : ℕ) : ℤ) = a) (((m * n₂ : ℕ) : ℤ) = a)
      (((m * n₁ : ℕ) : ℤ) ≡ a [ZMOD ((ℓ * ρ₁ : ℕ) : ℤ)])
      (((m * n₂ : ℕ) : ℤ) ≡ a [ZMOD ((ℓ * ρ₂ : ℕ) : ℤ)])
    have e : wgProg a M ℓ ρ₁ ρ₂ n₁ n₂ - wghG a N Cl x M ℓ ρ₁ ρ₂ n₁ n₂ =
        ∑ m ∈ mRange M, (psi0 ((m : ℝ) / M) *
          ((if ((m * n₁ : ℕ) : ℤ) ≡ a [ZMOD ((ℓ * ρ₁ : ℕ) : ℤ)] then (1 : ℝ) else 0) *
            (if ((m * n₂ : ℕ) : ℤ) ≡ a [ZMOD ((ℓ * ρ₂ : ℕ) : ℤ)] then 1 else 0)) -
          psi0 ((m : ℝ) / M) * ((if ((m * n₁ : ℕ) : ℤ) = a then 0 else
            if ((m * n₁ : ℕ) : ℤ) ≡ a [ZMOD ((ℓ * ρ₁ : ℕ) : ℤ)] then (1 : ℝ) else 0) *
            (if ((m * n₂ : ℕ) : ℤ) = a then 0 else
            if ((m * n₂ : ℕ) : ℤ) ≡ a [ZMOD ((ℓ * ρ₂ : ℕ) : ℤ)] then (1 : ℝ) else 0))) := by
      unfold wgProg wghG
      rw [← Finset.sum_sub_distrib]
      apply sum_congr rfl
      intro m _
      simp only [ΦWG, if_pos hg, ΦW, indK]
    have hlo : 0 ≤ wgProg a M ℓ ρ₁ ρ₂ n₁ n₂ - wghG a N Cl x M ℓ ρ₁ ρ₂ n₁ n₂ := by
      rw [e]; exact sum_nonneg fun m _ => (hpt m).1
    have hhi : wgProg a M ℓ ρ₁ ρ₂ n₁ n₂ - wghG a N Cl x M ℓ ρ₁ ρ₂ n₁ n₂ ≤
        wghD ℓ ρ₁ ρ₂ n₁ n₂ := by
      rw [e]
      refine (sum_le_sum fun m _ => (hpt m).2).trans ?_
      rw [sum_add_distrib]
      have s1 := wgh_diag_side a M (K := ℓ * ρ₂) (by omega : 0 < n₁) hK₂ hne
      have s2 := wgh_diag_side a M (K := ℓ * ρ₁) (by omega : 0 < n₂) hK₁ (Ne.symm hne)
      unfold wghD
      have s2' : ∑ m ∈ mRange M, (if ((m * n₂ : ℕ) : ℤ) = a ∧
          ((m * n₁ : ℕ) : ℤ) ≡ a [ZMOD ((ℓ * ρ₁ : ℕ) : ℤ)] then (1 : ℝ) else 0) ≤
          (if n₁ ≡ n₂ [MOD ℓ * ρ₁] ∧ n₁ ≠ n₂ then 1 else 0) := s2
      linarith
    rw [abs_le] at hp ⊢
    constructor <;> linarith [hp.1, hp.2]
  · rw [if_neg hg, if_neg hg, Complex.zero_re]
    have : wghG a N Cl x M ℓ ρ₁ ρ₂ n₁ n₂ = 0 := by
      unfold wghG; apply sum_eq_zero; intro m _; simp [ΦWG, hg]
    rw [this]; simp only [sub_zero, abs_zero]; linarith

end

end Goldbach1745928.V7.Lichtman
