import Goldbach1745928.V7.Lichtman.DispersionWbAux

/-!
# Aux for `LeafWbad`: non-generic tuples and the pointwise bound

`wbBad` collects the three ways a tuple with `ℓρᵢ ∣ Xᵢ = mnᵢ - a` can fail `goodK`
(a prime `p > z₀` with `p ∣ X₁`, `ℓp ∣ X₂`; a common prime `p > z₀` of `n₁, n₂`; a close pair).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- `X = mn - a`. -/
def wbX (a : ℤ) (m n : ℕ) : ℤ := ((m * n : ℕ) : ℤ) - a

/-- `τ(|mn - a|)`. -/
def wbD (a : ℤ) (m n : ℕ) : ℝ := ((wbX a m n).natAbs.divisors.card : ℝ)

def wbA (a : ℤ) (ℓ m n : ℕ) : Prop :=
  (ℓ : ℤ) ∣ wbX a m n ∧ wbX a m n ≠ 0 ∧ ℓ.Coprime a.natAbs

def wbBad (z N Cl x : ℝ) (a : ℤ) (ℓ m n₁ n₂ : ℕ) : Prop :=
  (∃ p : ℕ, p.Prime ∧ z < p ∧ p.Coprime a.natAbs ∧ (p : ℤ) ∣ wbX a m n₁ ∧
      ((ℓ * p : ℕ) : ℤ) ∣ wbX a m n₂) ∨
    (∃ p : ℕ, p.Prime ∧ z < p ∧ p ∣ n₁ ∧ p ∣ n₂ ∧ ¬ p ∣ ℓ ∧ (ℓ : ℤ) ∣ wbX a m n₂) ∨
    (|(n₁ : ℝ) - n₂| < N / Real.log x ^ Cl ∧ (ℓ : ℤ) ∣ wbX a m n₂)

def wbI (a : ℤ) (ℓ ρ m n : ℕ) : ℝ :=
  if ((ℓ * ρ : ℕ) : ℤ) ∣ wbX a m n ∧ wbX a m n ≠ 0 then 1 else 0

def wbW (z N Cl x : ℝ) (a : ℤ) (T₀ : ℝ) (ℓ m n₁ n₂ : ℕ) : ℝ :=
  (if wbA a ℓ m n₁ ∧ wbA a ℓ m n₂ ∧ wbBad z N Cl x a ℓ m n₁ n₂ ∧ wbD a m n₁ ≤ T₀ ∧
      wbD a m n₂ ≤ T₀ then 1 else 0) +
    (if wbA a ℓ m n₁ ∧ wbA a ℓ m n₂ then wbD a m n₁ * wbD a m n₂ / T₀ else 0)

theorem wbD_nonneg (a : ℤ) (m n : ℕ) : 0 ≤ wbD a m n := Nat.cast_nonneg _

theorem one_le_wbD {a : ℤ} {m n : ℕ} (h : wbX a m n ≠ 0) : 1 ≤ wbD a m n := by
  unfold wbD
  have : 0 < (wbX a m n).natAbs.divisors.card :=
    Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (Int.natAbs_ne_zero.mpr h)⟩
  exact_mod_cast this

theorem wbI_nonneg (a : ℤ) (ℓ ρ m n : ℕ) : 0 ≤ wbI a ℓ ρ m n := by
  unfold wbI; split_ifs <;> norm_num

theorem wbW_nonneg (z N Cl x : ℝ) (a : ℤ) {T₀ : ℝ} (hT : 0 < T₀) (ℓ m n₁ n₂ : ℕ) :
    0 ≤ wbW z N Cl x a T₀ ℓ m n₁ n₂ := by
  unfold wbW
  have := wbD_nonneg a m n₁; have := wbD_nonneg a m n₂
  apply add_nonneg <;> split_ifs <;> first | exact div_nonneg (mul_nonneg ‹_› ‹_›) hT.le | norm_num

/-- Tuples with `ℓρᵢ ∣ Xᵢ` failing `goodK` are `wbBad`. -/
theorem wb_bad_of_not_good {z N Cl x : ℝ} {a : ℤ} {ℓ ρ₁ ρ₂ m n₁ n₂ : ℕ}
    (hℓ : ℓ.Coprime a.natAbs) (hρ₁ : ρ₁.Coprime a.natAbs) (hρ₂ : ρ₂.Coprime a.natAbs)
    (hr₂ : AllPrimeFactorsGt z ρ₂) (hn₁ : AllPrimeFactorsGt z n₁)
    (h₁ : ((ℓ * ρ₁ : ℕ) : ℤ) ∣ wbX a m n₁) (h₂ : ((ℓ * ρ₂ : ℕ) : ℤ) ∣ wbX a m n₂)
    (hng : ¬ goodK a N Cl x ℓ ρ₁ ρ₂ n₁ n₂) : wbBad z N Cl x a ℓ m n₁ n₂ := by
  by_contra hb
  apply hng
  unfold wbBad at hb
  push Not at hb
  obtain ⟨hb1, hb2, hb3⟩ := hb
  have c₁ := wb_coprime_of_dvd (Nat.Coprime.mul_left hℓ hρ₁) h₁
  have c₂ := wb_coprime_of_dvd (Nat.Coprime.mul_left hℓ hρ₂) h₂
  have hℓ₁ : (ℓ : ℤ) ∣ wbX a m n₁ :=
    (Int.natCast_dvd_natCast.mpr (dvd_mul_right ℓ ρ₁)).trans h₁
  have hℓ₂ : (ℓ : ℤ) ∣ wbX a m n₂ :=
    (Int.natCast_dvd_natCast.mpr (dvd_mul_right ℓ ρ₂)).trans h₂
  have hX₁ : ∀ p, p ∣ ℓ * ρ₁ → (p : ℤ) ∣ wbX a m n₁ := fun p hp =>
    (Int.natCast_dvd_natCast.mpr hp).trans h₁
  have hX₂ : ∀ p, p ∣ ρ₂ → ((ℓ * p : ℕ) : ℤ) ∣ wbX a m n₂ := fun p hp =>
    (Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul_left ℓ hp)).trans h₂
  have h12 : ρ₁.Coprime ρ₂ := Nat.coprime_of_dvd fun p hp hp1 hp2 =>
    hb1 p hp (hr₂ p hp hp2) (Nat.Coprime.coprime_dvd_left hp2 hρ₂)
      (hX₁ p (dvd_mul_of_dvd_right hp1 ℓ)) (hX₂ p hp2)
  have h2ℓ : ρ₂.Coprime ℓ := Nat.coprime_of_dvd fun p hp hp2 hpl =>
    hb1 p hp (hr₂ p hp hp2) (Nat.Coprime.coprime_dvd_left hp2 hρ₂)
      (hX₁ p (dvd_mul_of_dvd_left hpl ρ₁)) (hX₂ p hp2)
  have hn1ℓ : n₁.Coprime ℓ := Nat.Coprime.coprime_dvd_right (dvd_mul_right ℓ ρ₁) c₁.2
  have hn1ρ : n₁.Coprime ρ₁ := Nat.Coprime.coprime_dvd_right (dvd_mul_left ρ₁ ℓ) c₁.2
  have hn2ℓ : n₂.Coprime ℓ := Nat.Coprime.coprime_dvd_right (dvd_mul_right ℓ ρ₂) c₂.2
  have hn2ρ : n₂.Coprime ρ₂ := Nat.Coprime.coprime_dvd_right (dvd_mul_left ρ₂ ℓ) c₂.2
  have hn12 : n₁.Coprime n₂ := Nat.coprime_of_dvd fun p hp h1 h2 => by
    refine hb2 p hp (hn₁ p hp h1) h1 h2 ?_ hℓ₂
    intro hpl
    have := Nat.dvd_gcd h1 hpl
    rw [hn1ℓ] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  refine ⟨Nat.Coprime.mul_right hρ₁ h12,
    Nat.Coprime.mul_right (Nat.Coprime.mul_right hρ₂ h2ℓ) h12.symm,
    Nat.modEq_iff_dvd.mpr (wb_dvd_sub_of_dvd hℓ hℓ₂ hℓ₁),
    Nat.Coprime.mul_right (Nat.Coprime.mul_right hn12 hn1ℓ) hn1ρ,
    Nat.Coprime.mul_right (Nat.Coprime.mul_right hn12.symm hn2ℓ) hn2ρ, ?_⟩
  exact not_lt.mp fun h => hb3 h hℓ₂

end

end Goldbach1745928.V7.Lichtman
