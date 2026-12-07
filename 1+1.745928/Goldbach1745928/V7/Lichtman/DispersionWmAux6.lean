import Goldbach1745928.V7.Lichtman.DispersionWmAux5

/-!
# `LeafWmain` helpers VI: the per-tuple bound

For a tuple `(ℓ, ρ₁, ρ₂)` (`D = ℓρ₁ρ₂`, `κ ≥ 0`), with `Y_t`, `X_t` the summands of `Ymain`, `Xmain`:
`|Y_t - X_t| ≤ κ V(ℓ)/D + κ Eₐ/D + κ τ(ℓ)τ(ρ₁)/(Dℓ) · (16 W (N+1) N/z + 4(N+1)² Σ_{p ∣ ℓρ₁} 1_{p ∣ ρ₂, z < p})`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem wm_abs_aCop_le (α : ℕ → ℝ) (hα : ∀ n, |α n| ≤ 1) {N : ℝ} (hN : 0 ≤ N) (k : ℕ) :
    |aCop α N k| ≤ N + 1 := by
  unfold aCop
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1 : ℝ)) fun n _ => ?_).trans ?_)
  · exact (show |(if n.Coprime k then α n else 0)| ≤ 1 by split_ifs <;> simp [hα])
  · rw [sum_const, nsmul_eq_mul, mul_one]; exact card_dyadic_le hN

theorem wm_ratio_le_tau {ℓ ρ₁ ρ₂ : ℕ} (hℓ : 0 < ℓ) (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) :
    (((ℓ * ρ₁) * (ℓ * ρ₂)).totient : ℝ) /
        ((((ℓ * ρ₁) * (ℓ * ρ₂) : ℕ) : ℝ) * ((ℓ * ρ₁).totient : ℝ) * ((ℓ * ρ₂).totient : ℝ)) ≤
      (ℓ.divisors.card : ℝ) * (ρ₁.divisors.card : ℝ) / (((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) * ℓ) := by
  have k1 : 0 < ℓ * ρ₁ := Nat.mul_pos hℓ h₁
  have k2 : 0 < ℓ * ρ₂ := Nat.mul_pos hℓ h₂
  rw [wm_ratio_gcd k1 k2]
  set g := (ℓ * ρ₁).gcd (ℓ * ρ₂)
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ k1
  have hφg : (0 : ℝ) < (g.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hg
  have t1 := wm_div_totient_le hg
  have t2 : (g.divisors.card : ℝ) ≤ ((ℓ * ρ₁).divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd k1.ne' (Nat.gcd_dvd_left _ _))
  have t3 : ((ℓ * ρ₁).divisors.card : ℝ) ≤ (ℓ.divisors.card : ℝ) * (ρ₁.divisors.card : ℝ) := by
    exact_mod_cast DivMoment.card_divisors_mul_le ℓ ρ₁
  have hk : (((ℓ * ρ₁) * (ℓ * ρ₂) : ℕ) : ℝ) = ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) * ℓ := by
    push_cast; ring
  have hD : (0 : ℝ) < ((ℓ * ρ₁ * ρ₂ : ℕ) : ℝ) * ℓ := by
    have : 0 < ℓ * ρ₁ * ρ₂ := Nat.mul_pos k1 h₂
    have : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    positivity
  rw [hk, ← div_div]
  rw [div_le_div_iff_of_pos_right hD]
  exact (t1.trans t2).trans t3

/-- `Eₐ`, the pair count of `wm_YZ_le`. -/
def wmEa (N h z W : ℝ) (ℓ : ℕ) : ℝ :=
  (N + 1) * ((1 + 2 * h / ℓ) + 2 * W * (N / (ℓ * z) + 1)) + (1 + 2 * N / ℓ) * (W * (4 * N / z))

/-- The bad-tuple indicator `Σ_{p ∣ ℓρ₁} 1_{p ∣ ρ₂, z < p}`. -/
def wmBad (z : ℝ) (ℓ ρ₁ ρ₂ : ℕ) : ℝ :=
  ∑ p ∈ (ℓ * ρ₁).primeFactors, (if p ∣ ρ₂ ∧ z < p then (1 : ℝ) else 0)

theorem wmBad_nonneg (z : ℝ) (ℓ ρ₁ ρ₂ : ℕ) : 0 ≤ wmBad z ℓ ρ₁ ρ₂ :=
  sum_nonneg fun _ _ => by split_ifs <;> norm_num

theorem wm_one_le_bad {z : ℝ} {a : ℤ} {ℓ ρ₁ ρ₂ : ℕ} (hℓ : 1 ≤ ℓ) (hρ₁ : ρ₁ ≠ 0)
    (hr₂ : AllPrimeFactorsGt z ρ₂) (ha₁ : ρ₁.Coprime a.natAbs) (ha₂ : ρ₂.Coprime a.natAbs)
    (hbad : ¬ (ρ₁.Coprime (a.natAbs * ρ₂) ∧ ρ₂.Coprime (a.natAbs * ℓ * ρ₁))) :
    1 ≤ wmBad z ℓ ρ₁ ρ₂ := by
  have : ∃ p, p.Prime ∧ p ∣ ℓ * ρ₁ ∧ p ∣ ρ₂ := by
    by_cases h1 : ρ₁.Coprime ρ₂
    · have h2 : ¬ ρ₂.Coprime (ℓ * ρ₁) := by
        intro h; apply hbad
        refine ⟨Nat.Coprime.mul_right ha₁ h1, ?_⟩
        rw [mul_assoc]; exact Nat.Coprime.mul_right ha₂ h
      obtain ⟨p, hp, d1, d2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h2
      exact ⟨p, hp, d2, d1⟩
    · obtain ⟨p, hp, d1, d2⟩ := Nat.Prime.not_coprime_iff_dvd.mp h1
      exact ⟨p, hp, d1.trans (dvd_mul_left _ _), d2⟩
  obtain ⟨p, hp, d1, d2⟩ := this
  have hmem : p ∈ (ℓ * ρ₁).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, d1, Nat.mul_ne_zero (by omega) hρ₁⟩
  have := Finset.single_le_sum (f := fun p => if p ∣ ρ₂ ∧ z < p then (1 : ℝ) else 0)
    (fun i _ => by split_ifs <;> norm_num) hmem
  simp only [if_pos (show p ∣ ρ₂ ∧ z < p from ⟨d2, hr₂ p hp d2⟩)] at this
  exact this

end

end Goldbach1745928.V7.Lichtman
