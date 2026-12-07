import Goldbach1745928.V7.Lichtman.DispersionWmAux3
import Goldbach1745928.V7.Lichtman.DispersionWbAux4

/-!
# `LeafWmain` helpers IV: counting the pairs removed by `goodK`

* `wm_prime_class_le` : `#{n₂ ≡ n₁ (ℓ) : ∃ p ∣ Y, p ∣ n₂} ≤ ω(Y)(N/(ℓz)+1)` (`p > z`, `p ∤ ℓ`);
* `wm_close_le` : `#{n₂ ≡ n₁ (ℓ) : |n₁ - n₂| < h} ≤ 1 + 2h/ℓ`;
* `wm_dvd_any_le` : `#{n ∼ N : (n, ρ) > 1} ≤ ω(ρ)·4N/z` for `z`-rough `ρ`;
* `wm_aCop_sub_le` : `|A(ℓ) - A(ℓρ)| ≤ ω(ρ)·4N/z`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem wm_prime_class_le {N : ℝ} (hN : 0 ≤ N) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n₁ Y : ℕ) (hY : Y ≠ 0)
    {z : ℝ} (hz : 0 < z) (hYp : ∀ p, p.Prime → p ∣ Y → z < p ∧ ¬ p ∣ ℓ) :
    ∑ n₂ ∈ dyadic N, (if ∃ p : ℕ, p.Prime ∧ p ∣ Y ∧ n₂ ≡ n₁ [MOD ℓ] ∧ p ∣ n₂
        then (1 : ℝ) else 0) ≤ (Y.primeFactors.card : ℝ) * (N / (ℓ * z) + 1) := by
  have hpt := fun n₂ => wb_ite_exists_le Y.primeFactors
    (fun p => p.Prime ∧ p ∣ Y ∧ n₂ ≡ n₁ [MOD ℓ] ∧ p ∣ n₂)
    (fun p hp => Nat.mem_primeFactors.mpr ⟨hp.1, hp.2.1, hY⟩)
  refine (sum_le_sum fun n₂ _ => hpt n₂).trans ?_
  rw [Finset.sum_comm]
  calc _ ≤ ∑ p ∈ Y.primeFactors, (N / (ℓ * z) + 1) := sum_le_sum fun p hp => ?_
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hp' := Nat.mem_primeFactors.mp hp
  obtain ⟨hzp, hpl⟩ := hYp p hp'.1 hp'.2.1
  refine (wb_class_lp_le hN hℓ hp'.1 _ ?_ hpl).trans ?_
  · intro n _ n' _ h h'
    refine ⟨?_, dvd_sub (Int.natCast_dvd_natCast.mpr h.2.2.2)
      (Int.natCast_dvd_natCast.mpr h'.2.2.2)⟩
    exact (Nat.ModEq.dvd (h.2.2.1.trans h'.2.2.1.symm))
      |> fun d => by rw [← neg_sub]; exact d.neg_right
  · have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
    push_cast
    gcongr

theorem wm_close_le {N : ℝ} (_hN : 0 ≤ N) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (n₁ : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    ∑ n₂ ∈ dyadic N, (if n₂ ≡ n₁ [MOD ℓ] ∧ |(n₁ : ℝ) - n₂| < h then (1 : ℝ) else 0) ≤
      1 + 2 * h / ℓ := by
  have hpt : ∀ n₂, (if n₂ ≡ n₁ [MOD ℓ] ∧ |(n₁ : ℝ) - n₂| < h then (1 : ℝ) else 0) ≤
      (if n₂ = n₁ then (1 : ℝ) else 0) +
        (if n₂ ≡ n₁ [MOD ℓ] ∧ n₂ ≠ n₁ ∧ |(n₂ : ℝ) - n₁| < h then 1 else 0) := by
    intro n₂
    by_cases hc : n₂ ≡ n₁ [MOD ℓ] ∧ |(n₁ : ℝ) - n₂| < h
    · rw [if_pos hc]
      by_cases he : n₂ = n₁
      · rw [if_pos he]; split_ifs <;> norm_num
      · rw [if_neg he, if_pos]
        · norm_num
        refine ⟨hc.1, he, ?_⟩
        rw [abs_sub_comm]; exact hc.2
    · rw [if_neg hc]; split_ifs <;> norm_num
  refine (sum_le_sum fun n₂ _ => hpt n₂).trans ?_
  rw [sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
  have h1 : (((dyadic N).filter (fun n₂ => n₂ = n₁)).card : ℝ) ≤ 1 := by
    have : ((dyadic N).filter (fun n₂ => n₂ = n₁)).card ≤ 1 :=
      Finset.card_le_one.mpr fun x hx y hy => by
        have e1 : x = n₁ := (mem_filter.mp hx).2
        have e2 : y = n₁ := (mem_filter.mp hy).2
        rw [e1, e2]
    exact_mod_cast this
  have h2 := wm_card_close_offdiag_le (dyadic N) hh (n₀ := n₁) (m := ℓ) (by omega)
  linarith

theorem wm_dvd_any_le {N : ℝ} (hN : 0 ≤ N) {ρ : ℕ} (hρ : ρ ≠ 0) {z : ℝ} (hz : 0 < z)
    (hr : AllPrimeFactorsGt z ρ) :
    ∑ n ∈ dyadic N, (if ¬ n.Coprime ρ then (1 : ℝ) else 0) ≤
      (ρ.primeFactors.card : ℝ) * (4 * N / z) := by
  have hpt : ∀ n, (if ¬ n.Coprime ρ then (1 : ℝ) else 0) ≤
      ∑ p ∈ ρ.primeFactors, (if p ∣ n then (1 : ℝ) else 0) := by
    intro n
    have := wb_ite_exists_le ρ.primeFactors (fun p => p.Prime ∧ p ∣ ρ ∧ p ∣ n)
      (fun p hp => Nat.mem_primeFactors.mpr ⟨hp.1, hp.2.1, hρ⟩)
    refine le_trans ?_ (this.trans (sum_le_sum fun p _ => ?_))
    · by_cases h1 : n.Coprime ρ
      · rw [if_neg (not_not.mpr h1)]; split_ifs <;> norm_num
      · obtain ⟨p, hp, h2, h3⟩ := Nat.Prime.not_coprime_iff_dvd.mp h1
        rw [if_pos h1, if_pos ⟨p, hp, h3, h2⟩]
    · by_cases h1 : p.Prime ∧ p ∣ ρ ∧ p ∣ n
      · rw [if_pos h1, if_pos h1.2.2]
      · rw [if_neg h1]; split_ifs <;> norm_num
  refine (sum_le_sum fun n _ => hpt n).trans ?_
  rw [Finset.sum_comm]
  calc _ ≤ ∑ p ∈ ρ.primeFactors, (4 * N / z) := sum_le_sum fun p hp => ?_
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hp' := Nat.mem_primeFactors.mp hp
  rw [Finset.sum_boole]
  refine (wm_card_dyadic_dvd_le hN hp'.1.pos).trans ?_
  have := hr p hp'.1 hp'.2.1
  gcongr

theorem wm_aCop_sub_le (α : ℕ → ℝ) (hα : ∀ n, |α n| ≤ 1) {N : ℝ} (hN : 0 ≤ N) (ℓ : ℕ)
    {ρ : ℕ} (hρ : ρ ≠ 0) {z : ℝ} (hz : 0 < z) (hr : AllPrimeFactorsGt z ρ) :
    |aCop α N ℓ - aCop α N (ℓ * ρ)| ≤ (ρ.primeFactors.card : ℝ) * (4 * N / z) := by
  unfold aCop
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun n _ => ?_).trans
    (wm_dvd_any_le hN hρ hz hr))
  by_cases h1 : n.Coprime ℓ
  · by_cases h2 : n.Coprime (ℓ * ρ)
    · rw [if_pos h1, if_pos h2]; simp only [sub_self, abs_zero]; split_ifs <;> norm_num
    · have h3 : ¬ n.Coprime ρ := fun h => h2 (Nat.Coprime.mul_right h1 h)
      rw [if_pos h1, if_neg h2, if_pos h3, sub_zero]; exact hα n
  · have h2 : ¬ n.Coprime (ℓ * ρ) := fun h => h1 (Nat.Coprime.coprime_mul_right_right h)
    rw [if_neg h1, if_neg h2]; simp only [sub_zero, abs_zero]; split_ifs <;> norm_num

end

end Goldbach1745928.V7.Lichtman
