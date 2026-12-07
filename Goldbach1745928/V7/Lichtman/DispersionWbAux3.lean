import Goldbach1745928.V7.Lichtman.DispersionWbAux2

/-!
# Aux for `LeafWbad`: divisor moments in a progression `j ≡ a (ℓ)`

* `wb_ap_sq_le` : `∑_{j ≤ X, j ≡ a (ℓ)} τ(j)² ≤ 128 (X/ℓ) (1 + log X)^256` for `(ℓ, a) = 1`,
  `ℓ² ≤ X` (Landreau: `τ(j) ≤ 8 τ(d)^4`, `d ∣ j`, `d² ≤ j`);
* `wb_ap_short_le` : `∑_{j ≤ X, ℓ ∣ j - a ≠ 0} τ(|j - a|/ℓ)^{2B}` via `sum_sq_term_le`
  after `k = (j - a)/ℓ`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem wb_card_dvd_ap_le {X : ℝ} (hX : 0 ≤ X) {ℓ d : ℕ} (hℓ : 1 ≤ ℓ) (hd : 1 ≤ d) {a : ℤ}
    (ha : ℓ.Coprime a.natAbs) :
    (((Icc 1 ⌊X⌋₊).filter (fun j : ℕ => (ℓ : ℤ) ∣ (j : ℤ) - a ∧ d ∣ j)).card : ℝ) ≤
      X / (d * ℓ : ℕ) + 1 := by
  apply wb_card_le_of_pairwise _ (Nat.one_le_iff_ne_zero.mpr (by positivity)) 0 X hX
  · intro j hj
    have := (mem_filter.mp hj).1
    have h2 : (j : ℝ) ≤ X := (Nat.le_floor_iff hX).mp (mem_Icc.mp this).2
    exact ⟨by positivity, by linarith⟩
  · intro j hj j' hj'
    have h1 := (mem_filter.mp hj).2
    have h2 := (mem_filter.mp hj').2
    have hcop : d.Coprime ℓ := by
      apply Nat.coprime_of_dvd
      intro p hp hpd hpl
      have hpj : (p : ℤ) ∣ (j : ℤ) := Int.natCast_dvd_natCast.mpr (hpd.trans h1.2)
      have hpja : (p : ℤ) ∣ (j : ℤ) - a := (Int.natCast_dvd_natCast.mpr hpl).trans h1.1
      have hpa : (p : ℤ) ∣ a := by have := dvd_sub hpj hpja; simpa using this
      have := Nat.dvd_gcd hpl (Int.natCast_dvd.mp hpa)
      rw [ha] at this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    have hd' : (d : ℤ) ∣ (j : ℤ) - j' :=
      dvd_sub (Int.natCast_dvd_natCast.mpr h1.2) (Int.natCast_dvd_natCast.mpr h2.2)
    have hl' : (ℓ : ℤ) ∣ (j : ℤ) - j' := by
      have := dvd_sub h1.1 h2.1
      rwa [show (j : ℤ) - a - ((j' : ℤ) - a) = (j : ℤ) - j' by ring] at this
    push_cast
    exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.mpr hcop) hd' hl'

/-- Pointwise Landreau: `τ(j)² ≤ 64 ∑_{d ≤ √X, d ∣ j} τ(d)^8`. -/
theorem wb_sq_card_le {X : ℝ} {j : ℕ} (hj : 1 ≤ j) (hjX : (j : ℝ) ≤ X) :
    ((j.divisors.card : ℝ)) ^ 2 ≤
      64 * ∑ d ∈ Icc 1 ⌊Real.sqrt X⌋₊, (if d ∣ j then ((d.divisors.card : ℝ)) ^ 8 else 0) := by
  obtain ⟨d, hdj, hdd, hτ⟩ := DivMoment.exists_small_divisor_card_le hj
  have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdj hj
  have hdX : (d : ℝ) ≤ Real.sqrt X := by
    apply Real.le_sqrt_of_sq_le
    have : ((d * d : ℕ) : ℝ) ≤ j := by exact_mod_cast hdd
    push_cast at this; nlinarith
  have hdmem : d ∈ Icc 1 ⌊Real.sqrt X⌋₊ := mem_Icc.mpr ⟨hd1, Nat.le_floor hdX⟩
  have hτ' : (j.divisors.card : ℝ) ≤ 8 * (d.divisors.card : ℝ) ^ 4 := by exact_mod_cast hτ
  have h0 : (0 : ℝ) ≤ j.divisors.card := Nat.cast_nonneg _
  have hs := Finset.single_le_sum (f := fun d' => if d' ∣ j then
    ((d'.divisors.card : ℝ)) ^ 8 else 0) (fun d' _ => by split_ifs <;> positivity) hdmem
  simp only [hdj, if_true] at hs
  calc ((j.divisors.card : ℝ)) ^ 2 ≤ (8 * (d.divisors.card : ℝ) ^ 4) ^ 2 :=
        pow_le_pow_left₀ h0 hτ' 2
    _ = 64 * (d.divisors.card : ℝ) ^ 8 := by ring
    _ ≤ _ := by gcongr

theorem wb_one_add_log_le {c X : ℝ} (hc : 1 ≤ c) (hX : 1 ≤ X) :
    1 + Real.log (c * X) ≤ c * (1 + Real.log X) := by
  rw [Real.log_mul (by linarith) (by linarith)]
  have := Real.log_le_sub_one_of_pos (show 0 < c by linarith)
  have := Real.log_nonneg hX
  nlinarith

-- PLACEHOLDER_AP1
end

end Goldbach1745928.V7.Lichtman
