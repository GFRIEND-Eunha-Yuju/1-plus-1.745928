import Goldbach1745928.V7.Spectral.ExceptionalTq

/-!
# The level switch `q ↔ c` of Lemma 9.2 (DI Lemma 8.1), combinatorial part (owner: spec2)

`∑_{q≤L₀} W(q) ∑_{k≤K₀} [q∣k] X_k = ∑_{c≤K₀} ∑_{k≤K₀} [c∣k] W(k/c) X_k` (`K₀ ≤ L₀`).
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral

lemma divisors_sum_eq (k L0 : ℕ) (hk : 1 ≤ k) (hkL : k ≤ L0) (W : ℕ → ℂ) :
    ∑ q ∈ Icc 1 L0, (if q ∣ k then W q else 0) = ∑ q ∈ k.divisors, W q := by
  rw [← Finset.sum_filter]
  congr 1
  ext q
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, -⟩
    have := Nat.le_of_dvd (by omega) h
    have : 0 < q := Nat.pos_of_dvd_of_pos h (by omega)
    exact ⟨⟨by omega, by omega⟩, h⟩

theorem switch_div (K0 L0 : ℕ) (hKL : K0 ≤ L0) (W X : ℕ → ℂ) :
    ∑ q ∈ Icc 1 L0, W q * ∑ k ∈ Icc 1 K0, (if q ∣ k then X k else 0) =
      ∑ c ∈ Icc 1 K0, ∑ k ∈ Icc 1 K0, (if c ∣ k then W (k / c) * X k else 0) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (Finset.mem_Icc.mp hk).1
  have hkK := (Finset.mem_Icc.mp hk).2
  have e1 : ∑ q ∈ Icc 1 L0, W q * (if q ∣ k then X k else 0) =
      (∑ q ∈ Icc 1 L0, if q ∣ k then W q else 0) * X k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  have e2 : ∑ c ∈ Icc 1 K0, (if c ∣ k then W (k / c) * X k else 0) =
      (∑ c ∈ Icc 1 K0, if c ∣ k then W (k / c) else 0) * X k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [e1, e2, divisors_sum_eq k L0 hk1 (hkK.trans hKL),
    divisors_sum_eq k K0 hk1 hkK (fun c => W (k / c)), Nat.sum_div_divisors]

end Goldbach1745928.V7.Spectral
