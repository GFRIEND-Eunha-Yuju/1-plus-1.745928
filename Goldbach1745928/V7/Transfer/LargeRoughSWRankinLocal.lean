import Mathlib

/-!
# `lem:rough-sw` helpers: local Rankin factors

The Rankin weight `s^η/φ(s)` (same as `Lichtman.rkF`, restated here to keep imports light)
and its local Euler factors: `≤ 1 + 24/p` when `η log p ≤ 1`, and `≤ 7` for every prime.
-/

namespace Goldbach1745928.V7.Transfer.RoughSW

open Finset Real

noncomputable section

/-- Rankin weight `s^η / φ(s)`. -/
def rkF (η : ℝ) (s : ℕ) : ℝ := (s : ℝ) ^ η / (s.totient : ℝ)

theorem rkF_nonneg (η : ℝ) (s : ℕ) : 0 ≤ rkF η s :=
  div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)

theorem rkF_one (η : ℝ) : rkF η 1 = 1 := by simp [rkF]

theorem rkF_mul (η : ℝ) {m n : ℕ} (h : m.Coprime n) :
    rkF η (m * n) = rkF η m * rkF η n := by
  unfold rkF
  rw [Nat.totient_mul h, Nat.cast_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_mul_div_comm]

theorem rkF_prime_pow_le (η : ℝ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    rkF η (p ^ (n + 1)) ≤ 2 * ((p : ℝ) ^ η / p) ^ (n + 1) := by
  unfold rkF
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  rw [Nat.totient_prime_pow hp (Nat.succ_pos n), Nat.succ_sub_one]
  have hφ : ((p ^ n * (p - 1) : ℕ) : ℝ) = (p : ℝ) ^ n * ((p : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_le, Nat.cast_one]
  rw [hφ, Nat.cast_pow]
  have hA : ((p : ℝ) ^ (n + 1)) ^ η = ((p : ℝ) ^ η) ^ (n + 1) := by
    rw [← Real.rpow_natCast ((p : ℝ)) (n + 1), ← Real.rpow_natCast ((p : ℝ) ^ η) (n + 1),
      ← Real.rpow_mul hp0.le, ← Real.rpow_mul hp0.le]
    congr 1
    ring
  rw [hA]
  have hA0 : 0 ≤ ((p : ℝ) ^ η) ^ (n + 1) := pow_nonneg (Real.rpow_nonneg hp0.le _) _
  have hpn : 0 < (p : ℝ) ^ n := pow_pos hp0 n
  have hden : (p : ℝ) ^ (n + 1) / 2 ≤ (p : ℝ) ^ n * ((p : ℝ) - 1) := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hp2 hpn.le]
  calc ((p : ℝ) ^ η) ^ (n + 1) / ((p : ℝ) ^ n * ((p : ℝ) - 1))
      ≤ ((p : ℝ) ^ η) ^ (n + 1) / ((p : ℝ) ^ (n + 1) / 2) :=
        div_le_div_of_nonneg_left hA0 (by positivity) hden
    _ = 2 * ((p : ℝ) ^ η / p) ^ (n + 1) := by
        rw [div_pow]
        field_simp

/-- For `η ≤ 1/2`, the ratio `r = p^η/p` satisfies `r ≤ 3/4`. -/
theorem rk_ratio_le {η : ℝ} (hη2 : η ≤ 1 / 2) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ η / p ≤ 3 / 4 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  have hr0 : 0 ≤ (p : ℝ) ^ η / p := by positivity
  have h2η : (p : ℝ) ^ η * (p : ℝ) ^ η ≤ p := by
    rw [← Real.rpow_add hp0]
    calc (p : ℝ) ^ (η + η) ≤ (p : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = p := Real.rpow_one _
  have hrr : ((p : ℝ) ^ η / p) * ((p : ℝ) ^ η / p) ≤ 1 / 2 := by
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

theorem rk_local_summable {η : ℝ} (hη2 : η ≤ 1 / 2) {p : ℕ} (hp : p.Prime) :
    Summable (fun n : ℕ => rkF η (p ^ n)) := by
  have hr0 : 0 ≤ (p : ℝ) ^ η / p := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hr1 := rk_ratio_le hη2 hp
  have hle : ∀ n : ℕ, rkF η (p ^ n) ≤ 2 * ((p : ℝ) ^ η / p) ^ n := by
    intro n
    cases n with
    | zero => rw [pow_zero, rkF_one, pow_zero]; norm_num
    | succ n => exact rkF_prime_pow_le η hp n
  exact Summable.of_nonneg_of_le (fun n => rkF_nonneg η _) hle
    ((summable_geometric_of_lt_one hr0 (by linarith)).mul_left 2)

/-- Local Euler factor: `∑_n p^{nη}/φ(p^n) ≤ 1 + 24/p` when `η ≤ 1/2` and `η log p ≤ 1`. -/
theorem rk_local_tsum {η : ℝ} (hη2 : η ≤ 1 / 2) {p : ℕ} (hp : p.Prime)
    (hlog : η * Real.log p ≤ 1) :
    ∑' n : ℕ, rkF η (p ^ n) ≤ 1 + 24 / p := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (p : ℝ) ^ η / p := ⟨_, rfl⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr34 : r ≤ 3 / 4 := hr ▸ rk_ratio_le hη2 hp
  have hA3 : (p : ℝ) ^ η ≤ 3 := by
    rw [Real.rpow_def_of_pos hp0]
    calc Real.exp (Real.log p * η) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr (by linarith [mul_comm (Real.log p) η])
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hrle : r ≤ 3 / p := by rw [hr]; exact div_le_div_of_nonneg_right hA3 hp0.le
  have hs := rk_local_summable hη2 hp
  rw [hs.tsum_eq_zero_add, pow_zero, rkF_one]
  have hshift : Summable (fun n : ℕ => rkF η (p ^ (n + 1))) :=
    (summable_nat_add_iff 1).mpr hs
  have hg1 : Summable (fun n : ℕ => 2 * r * r ^ n) :=
    (summable_geometric_of_lt_one hr0 (by linarith)).mul_left (2 * r)
  have h1 : ∑' n : ℕ, rkF η (p ^ (n + 1)) ≤ ∑' n : ℕ, 2 * r * r ^ n := by
    refine Summable.tsum_le_tsum (fun n => ?_) hshift hg1
    have := rkF_prime_pow_le η hp n
    rw [← hr] at this
    calc _ ≤ _ := this
      _ = 2 * r * r ^ n := by ring
  have h2 : ∑' n : ℕ, 2 * r * r ^ n = 2 * r * (1 - r)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith)]
  have h3 : 2 * r * (1 - r)⁻¹ ≤ 8 * r := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith
  have h4 : 8 * r ≤ 24 / p := by
    calc 8 * r ≤ 8 * (3 / p) := by linarith
      _ = 24 / p := by ring
  linarith


/-- Local Euler factor for any prime: `∑_n p^{nη}/φ(p^n) ≤ 7` when `η ≤ 1/2`. -/
theorem rk_local_tsum_le_seven {η : ℝ} (hη2 : η ≤ 1 / 2) {p : ℕ} (hp : p.Prime) :
    ∑' n : ℕ, rkF η (p ^ n) ≤ 7 := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (p : ℝ) ^ η / p := ⟨_, rfl⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr34 : r ≤ 3 / 4 := hr ▸ rk_ratio_le hη2 hp
  have hs := rk_local_summable hη2 hp
  rw [hs.tsum_eq_zero_add, pow_zero, rkF_one]
  have hshift : Summable (fun n : ℕ => rkF η (p ^ (n + 1))) :=
    (summable_nat_add_iff 1).mpr hs
  have hg1 : Summable (fun n : ℕ => 2 * r * r ^ n) :=
    (summable_geometric_of_lt_one hr0 (by linarith)).mul_left (2 * r)
  have h1 : ∑' n : ℕ, rkF η (p ^ (n + 1)) ≤ ∑' n : ℕ, 2 * r * r ^ n := by
    refine Summable.tsum_le_tsum (fun n => ?_) hshift hg1
    have := rkF_prime_pow_le η hp n
    rw [← hr] at this
    calc _ ≤ _ := this
      _ = 2 * r * r ^ n := by ring
  have h2 : ∑' n : ℕ, 2 * r * r ^ n = 2 * r * (1 - r)⁻¹ := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 (by linarith)]
  have h3 : 2 * r * (1 - r)⁻¹ ≤ 6 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    nlinarith
  linarith

end

end Goldbach1745928.V7.Transfer.RoughSW
