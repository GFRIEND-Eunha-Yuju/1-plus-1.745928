import Goldbach1745928.V7.Lichtman.Lemma51Outer
import Goldbach1745928.V7.Lichtman.Lemma51Bump

/-!
# Lemma 5.1, step 5: expanding `|I(f,b,c)|²`

`|I|² = ∑_{s₁,s₂,h₁,h₂} λ'_{s₁} \bar λ'_{s₂} e(af(h₁s₂ - h₂s₁)\overline{bs₁s₂}/c)`
over `(s₁s₂, |a|c) = 1` (Lichtman p. 16).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem eC_conj (t : ℝ) : (starRingEnd ℂ) (eC t) = eC (-t) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  push_cast; ring

theorem eC_add (s t : ℝ) : eC (s + t) = eC s * eC t := by
  unfold eC
  rw [← Complex.exp_add]
  congr 1
  push_cast; ring

/-- Phase combination: for `(bs₁s₂, c) = 1`,
`e(A h₁ \overline{bs₁}/c) \bar e(A h₂ \overline{bs₂}/c) = e(A(h₁s₂-h₂s₁)\overline{bs₁s₂}/c)`. -/
theorem phase_combine (A h₁ h₂ : ℤ) (b s₁ s₂ c : ℕ) (hc : 0 < c)
    (hcop : (b * s₁ * s₂).Coprime c) :
    eC ((A : ℝ) * h₁ * invMod (b * s₁) c / (c : ℕ)) *
        (starRingEnd ℂ) (eC ((A : ℝ) * h₂ * invMod (b * s₂) c / (c : ℕ))) =
      eC ((A : ℝ) * ((h₁ * s₂ - h₂ * s₁ : ℤ) : ℝ) * invMod (b * s₁ * s₂) c / (c : ℕ)) := by
  rw [eC_conj, ← eC_add]
  have k1 := invMod_mul_cancel (u := b * s₁) (w := s₂) hc hcop
  have hcop2 : (b * s₂ * s₁).Coprime c := by
    rw [show b * s₂ * s₁ = b * s₁ * s₂ by ring]; exact hcop
  have k2 := invMod_mul_cancel (u := b * s₂) (w := s₁) hc hcop2
  rw [show b * s₂ * s₁ = b * s₁ * s₂ by ring] at k2
  have e1 : (A : ℝ) * h₁ * (invMod (b * s₁) c : ℕ) / (c : ℕ) +
      -((A : ℝ) * h₂ * (invMod (b * s₂) c : ℕ) / (c : ℕ)) =
      ((A * h₁ * (invMod (b * s₁) c : ℕ) - A * h₂ * (invMod (b * s₂) c : ℕ) : ℤ) : ℝ) /
        (c : ℕ) := by
    push_cast; ring
  have e2 : (A : ℝ) * ((h₁ * s₂ - h₂ * s₁ : ℤ) : ℝ) * (invMod (b * s₁ * s₂) c : ℕ) / (c : ℕ) =
      ((A * (h₁ * s₂ - h₂ * s₁) * (invMod (b * s₁ * s₂) c : ℕ) : ℤ) : ℝ) / (c : ℕ) := by
    push_cast; ring
  rw [e1, e2]
  apply eC_div_congr hc
  push_cast at k1 k2 ⊢
  rw [← k1, ← k2]
  ring

/-- **Expansion of `|I|²`.** -/
theorem normSq_lemma51I (l : ℕ → ℂ) (η : ℤ → ℂ) (a f : ℤ) (b c : ℕ) (S H' : ℝ) (hc : 0 < c)
    (hbc : b.Coprime c) :
    ((‖lemma51Ieta l η a f b c S H'‖ ^ 2 : ℝ) : ℂ) =
      ∑ s₁ ∈ dyadic S, ∑ s₂ ∈ dyadic S, ∑ h₁ ∈ hRange H', ∑ h₂ ∈ hRange H',
        if (s₁ * s₂).Coprime (a.natAbs * c) then
          l s₁ * (starRingEnd ℂ) (l s₂) * (η h₁ * (starRingEnd ℂ) (η h₂)) *
            eC (((a * f : ℤ) : ℝ) * ((h₁ * s₂ - h₂ * s₁ : ℤ) : ℝ) *
              invMod (b * s₁ * s₂) c / (c : ℕ))
        else 0 := by
  have hI : ∀ s₁ : ℕ, ∀ h : ℤ, eC ((a : ℝ) * h * f * invMod (b * s₁) c / (c : ℕ)) =
      eC (((a * f : ℤ) : ℝ) * h * invMod (b * s₁) c / (c : ℕ)) := by
    intro s₁ h; congr 1; push_cast; ring
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  unfold lemma51Ieta
  rw [Finset.sum_filter, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun s₁ _ => ?_)
  refine Finset.sum_congr rfl (fun s₂ _ => ?_)
  by_cases h1 : s₁.Coprime (a.natAbs * c)
  swap
  · have : ¬ (s₁ * s₂).Coprime (a.natAbs * c) := fun h => h1 (Nat.Coprime.coprime_mul_right h)
    simp [h1, this]
  by_cases h2 : s₂.Coprime (a.natAbs * c)
  swap
  · have : ¬ (s₁ * s₂).Coprime (a.natAbs * c) := fun h => h2 (Nat.Coprime.coprime_mul_left h)
    simp [h2, this]
  have h12 : (s₁ * s₂).Coprime (a.natAbs * c) := Nat.Coprime.mul_left h1 h2
  rw [if_pos h1, if_pos h2]
  simp only [if_pos h12, map_mul, map_sum]
  rw [mul_mul_mul_comm, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun h₁ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun h₂ _ => ?_)
  rw [hI, hI]
  have hcop : (b * s₁ * s₂).Coprime c :=
    Nat.Coprime.mul_left (Nat.Coprime.mul_left hbc (Nat.Coprime.coprime_mul_left_right h1))
      (Nat.Coprime.coprime_mul_left_right h2)
  rw [← phase_combine (a * f) h₁ h₂ b s₁ s₂ c hc hcop]
  ring

/-- The `(b,c)` weight `ψ(b/T_b) ψ(c/T_c)`. -/
def gbc (Tb Tc : ℝ) (b c : ℕ) : ℝ := bumpT Tb b * bumpT Tc c

/-- Lichtman's `W₄` for one pair of smooth pieces (`D = 4T_b/5`, `C = 4T_c/5`). -/
def W4 (l : ℕ → ℂ) (η : ℤ → ℂ) (a : ℤ) (S H' F Tb Tc : ℝ) : ℝ :=
  ∑ f ∈ hRange F, ∑ b ∈ Icc 1 ⌊2 * (4 / 5 * Tb)⌋₊, ∑ c ∈ Icc 1 ⌊2 * (4 / 5 * Tc)⌋₊,
    if b.Coprime c then gbc Tb Tc b c * ‖lemma51Ieta l η a f b c S H'‖ ^ 2 else 0

/-- The inner `(b,c)` sum `V(y,z) = ∑_{(zb,c)=1} g(b,c) e(ay\overline{zb}/c)`. -/
def Vyz (a : ℤ) (Tb Tc : ℝ) (y : ℤ) (z : ℕ) : ℂ :=
  ∑ b ∈ Icc 1 ⌊2 * (4 / 5 * Tb)⌋₊, ∑ c ∈ Icc 1 ⌊2 * (4 / 5 * Tc)⌋₊,
    if (z * b).Coprime c then
      (gbc Tb Tc b c : ℂ) * eC (((a * y : ℤ) : ℝ) * invMod (z * b) c / (c : ℕ))
    else 0

/-- `k = h₁s₂ - h₂s₁`. -/
def kOf (s₁ s₂ : ℕ) (h₁ h₂ : ℤ) : ℤ := h₁ * s₂ - h₂ * s₁

theorem sum_comm4 {X A B C D : Type*} (sX : Finset X) (sA : Finset A) (sB : Finset B)
    (sC : Finset C) (sD : Finset D) (F : X → A → B → C → D → ℂ) :
    ∑ x ∈ sX, ∑ a ∈ sA, ∑ b ∈ sB, ∑ c ∈ sC, ∑ d ∈ sD, F x a b c d =
      ∑ a ∈ sA, ∑ b ∈ sB, ∑ c ∈ sC, ∑ d ∈ sD, ∑ x ∈ sX, F x a b c d := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_comm]

/-- **Expansion of `W₄`.** -/
theorem W4_expand (l : ℕ → ℂ) (η : ℤ → ℂ) (a : ℤ) (S H' F Tb Tc : ℝ) :
    (W4 l η a S H' F Tb Tc : ℂ) =
      ∑ s₁ ∈ dyadic S, ∑ s₂ ∈ dyadic S, ∑ h₁ ∈ hRange H', ∑ h₂ ∈ hRange H',
        if (s₁ * s₂).Coprime a.natAbs then
          l s₁ * (starRingEnd ℂ) (l s₂) * (η h₁ * (starRingEnd ℂ) (η h₂)) *
            ∑ f ∈ hRange F, Vyz a Tb Tc (f * kOf s₁ s₂ h₁ h₂) (s₁ * s₂)
        else 0 := by
  unfold W4
  rw [Complex.ofReal_sum]
  have hterm : ∀ f : ℤ, ∀ b ∈ Icc 1 ⌊2 * (4 / 5 * Tb)⌋₊, ∀ c ∈ Icc 1 ⌊2 * (4 / 5 * Tc)⌋₊,
      ((if b.Coprime c then gbc Tb Tc b c * ‖lemma51Ieta l η a f b c S H'‖ ^ 2 else 0 : ℝ) : ℂ) =
      ∑ s₁ ∈ dyadic S, ∑ s₂ ∈ dyadic S, ∑ h₁ ∈ hRange H', ∑ h₂ ∈ hRange H',
        if (s₁ * s₂).Coprime a.natAbs then
          l s₁ * (starRingEnd ℂ) (l s₂) * (η h₁ * (starRingEnd ℂ) (η h₂)) *
            (if (s₁ * s₂ * b).Coprime c then
              (gbc Tb Tc b c : ℂ) * eC (((a * (f * kOf s₁ s₂ h₁ h₂) : ℤ) : ℝ) *
                invMod (s₁ * s₂ * b) c / (c : ℕ))
            else 0)
        else 0 := by
    intro f b _ c hc
    have hc0 : 0 < c := (Finset.mem_Icc.mp hc).1
    by_cases hbc : b.Coprime c
    · rw [if_pos hbc, Complex.ofReal_mul, normSq_lemma51I l η a f b c S H' hc0 hbc, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s₁ _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun s₂ _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun h₁ _ => ?_)
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun h₂ _ => ?_)
      have hiff : (s₁ * s₂).Coprime (a.natAbs * c) ↔
          (s₁ * s₂).Coprime a.natAbs ∧ (s₁ * s₂ * b).Coprime c := by
        rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_left (m := s₁ * s₂)]
        exact ⟨fun h => ⟨h.1, h.2, hbc⟩, fun h => ⟨h.1, h.2.1⟩⟩
      by_cases h1 : (s₁ * s₂).Coprime a.natAbs
      · by_cases h2 : (s₁ * s₂ * b).Coprime c
        · rw [if_pos (hiff.mpr ⟨h1, h2⟩), if_pos h1, if_pos h2]
          have e1 : b * s₁ * s₂ = s₁ * s₂ * b := by ring
          rw [e1]
          have e2 : ((a * f : ℤ) : ℝ) * ((h₁ * s₂ - h₂ * s₁ : ℤ) : ℝ) =
              ((a * (f * kOf s₁ s₂ h₁ h₂) : ℤ) : ℝ) := by
            unfold kOf; push_cast; ring
          rw [e2]; ring
        · rw [if_neg (fun h => h2 (hiff.mp h).2), if_pos h1, if_neg h2]; simp
      · rw [if_neg (fun h => h1 (hiff.mp h).1), if_neg h1, mul_zero]
    · rw [if_neg hbc, Complex.ofReal_zero]
      symm
      refine Finset.sum_eq_zero (fun s₁ _ => Finset.sum_eq_zero (fun s₂ _ =>
        Finset.sum_eq_zero (fun h₁ _ => Finset.sum_eq_zero (fun h₂ _ => ?_))))
      have : ¬ (s₁ * s₂ * b).Coprime c := fun h => hbc (Nat.Coprime.coprime_mul_left h)
      simp [this]
  simp only [Complex.ofReal_sum]
  rw [Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun b hb =>
    Finset.sum_congr rfl (fun c hc => hterm f b hb c hc)))]
  rw [Finset.sum_congr rfl (fun f _ => Finset.sum_congr rfl (fun b _ => sum_comm4 _ _ _ _ _ _))]
  rw [Finset.sum_congr rfl (fun f _ => sum_comm4 _ _ _ _ _ _)]
  rw [sum_comm4]
  refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ =>
    Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun h₂ _ => ?_))))
  split_ifs with h1
  · unfold Vyz
    simp only [Finset.mul_sum]
  · simp

end

end Goldbach1745928.V7.Lichtman
