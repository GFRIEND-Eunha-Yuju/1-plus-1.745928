import Goldbach1745928.V7.Lichtman.DispersionAssemble
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryPoissonTail
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryArithmeticPoisson

/-! # `LeafWgood`, auxiliary 1: the CRT residue of a generic tuple -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

/-- `u · invMod u v ≡ 1 (mod v)` in `ℤ`. -/
theorem wg_invMod_modEq {u v : ℕ} (hv : 0 < v) (h : u.Coprime v) :
    (u : ℤ) * (invMod u v : ℤ) ≡ 1 [ZMOD (v : ℤ)] := by
  have := invMod_spec hv h
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast at this ⊢
  exact this

/-- The CRT residue `b = a(uρ₂ + vℓρ₁)`, `u = \overline{n₁ρ₂} (ℓρ₁)`, `v = \overline{n₂ℓρ₁} (ρ₂)`. -/
def wgRes (a : ℤ) (ℓ ρ₁ ρ₂ n₁ n₂ : ℕ) : ℤ :=
  a * ((invMod (n₁ * ρ₂) (ℓ * ρ₁) : ℤ) * (ρ₂ : ℤ) +
    (invMod (n₂ * ℓ * ρ₁) ρ₂ : ℤ) * ((ℓ * ρ₁ : ℕ) : ℤ))

/-- **CRT**: `mn₁ ≡ a (ℓρ₁) ∧ mn₂ ≡ a (ℓρ₂) ⟺ m ≡ b (ℓρ₁ρ₂)`. -/
theorem wg_crt (a : ℤ) {ℓ ρ₁ ρ₂ n₁ n₂ : ℕ} (hℓ : 0 < ℓ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂)
    (h12 : ρ₂.Coprime (ℓ * ρ₁)) (hn : n₁ ≡ n₂ [MOD ℓ]) (h1 : n₁.Coprime (ℓ * ρ₁))
    (h2 : n₂.Coprime ρ₂) (m : ℕ) :
    ((((m * n₁ : ℕ) : ℤ) ≡ a [ZMOD ((ℓ * ρ₁ : ℕ) : ℤ)]) ∧
      (((m * n₂ : ℕ) : ℤ) ≡ a [ZMOD ((ℓ * ρ₂ : ℕ) : ℤ)])) ↔
      (m : ℤ) ≡ wgRes a ℓ ρ₁ ρ₂ n₁ n₂ [ZMOD ((ℓ * ρ₁ * ρ₂ : ℕ) : ℤ)] := by
  have hu := wg_invMod_modEq (by positivity : 0 < ℓ * ρ₁) (Nat.coprime_mul_iff_left.mpr ⟨h1, h12⟩)
  have hv := wg_invMod_modEq hρ₂
    (by rw [mul_assoc]; exact Nat.coprime_mul_iff_left.mpr ⟨h2, h12.symm⟩ : (n₂ * ℓ * ρ₁).Coprime ρ₂)
  have hn' : (n₁ : ℤ) ≡ n₂ [ZMOD (ℓ : ℤ)] := Int.natCast_modEq_iff.mpr hn
  have hcop : ((ℓ : ℤ) * ρ₁).natAbs.Coprime (ρ₂ : ℤ).natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast, Int.natAbs_natCast]
    exact h12.symm
  have hcop' : (ℓ : ℤ).natAbs.Coprime (ρ₂ : ℤ).natAbs := by
    rw [Int.natAbs_natCast, Int.natAbs_natCast]
    exact (Nat.Coprime.coprime_dvd_right (dvd_mul_right ℓ ρ₁) h12).symm
  unfold wgRes
  set u := invMod (n₁ * ρ₂) (ℓ * ρ₁)
  set v := invMod (n₂ * ℓ * ρ₁) ρ₂
  rw [Int.modEq_iff_dvd] at hu hv hn'
  obtain ⟨s, hs⟩ := hu
  obtain ⟨t, ht⟩ := hv
  obtain ⟨w, hw⟩ := hn'
  push_cast at hs ht ⊢
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [Int.modEq_iff_dvd] at h₁ h₂
    obtain ⟨α, hα⟩ := h₁
    obtain ⟨β, hβ⟩ := h₂
    rw [show (ℓ : ℤ) * ρ₁ * ρ₂ = (ℓ * ρ₁) * ρ₂ by ring, ← Int.modEq_and_modEq_iff_modEq_mul hcop]
    constructor
    · rw [Int.modEq_iff_dvd]
      exact ⟨a * v + α * ρ₂ * u - m * s, by linear_combination (-(m : ℤ)) * hs + (ρ₂ * u) * hα⟩
    · rw [Int.modEq_iff_dvd]
      exact ⟨a * u + ℓ * β * (ℓ * ρ₁) * v - m * t, by
        linear_combination (-(m : ℤ)) * ht + ((ℓ : ℤ) * ρ₁ * v) * hβ⟩
  · intro h
    rw [Int.modEq_iff_dvd] at h
    obtain ⟨γ, hγ⟩ := h
    have e1 : (a : ℤ) - m * n₁ = ℓ * ρ₁ * (a * s - a * v * n₁ + γ * ρ₂ * n₁) := by
      linear_combination (a : ℤ) * hs + (n₁ : ℤ) * hγ
    refine ⟨?_, ?_⟩
    · rw [Int.modEq_iff_dvd]
      exact ⟨_, e1⟩
    · rw [Int.modEq_iff_dvd]
      rw [← Int.modEq_iff_dvd, ← Int.modEq_and_modEq_iff_modEq_mul hcop']
      constructor
      · rw [Int.modEq_iff_dvd]
        exact ⟨ρ₁ * (a * s - a * v * n₁ + γ * ρ₂ * n₁) - m * w, by
          linear_combination e1 - (m : ℤ) * hw⟩
      · rw [Int.modEq_iff_dvd]
        exact ⟨-(a * u * n₂) + a * t + γ * ℓ * ρ₁ * n₂, by
          linear_combination (a : ℤ) * ht + (n₂ : ℤ) * hγ⟩

end

end Goldbach1745928.V7.Lichtman
