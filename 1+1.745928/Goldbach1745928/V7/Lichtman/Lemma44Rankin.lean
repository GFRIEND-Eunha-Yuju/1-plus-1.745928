import Goldbach1745928.V7.Lichtman.Lemma44
import Goldbach1745928.V7.Lichtman.Prop52Proof
import MathlibNt.SieveTheory.Arithmetic.MertensTheorem
import MathlibNt.AnalyticNumberTheory.LargeSieve.DirectConductorWeight

/-!
# Rankin's trick for moduli with a large smooth part: proof of `SmoothModuliRecip`

`∑_{q∼Q, sm(q;z₀)>y₀} 1/φ(q) ≤ (∑_{s z₀-smooth, s>y₀} 1/φ(s)) (∑_{t≤2Q} 1/φ(t))`,
and with `η = 1/log z₀`, `∑_{s>y₀} 1/φ(s) ≤ y₀^{-η} ∏_{p≤z₀} (1 + 24/p)
≤ exp(-(log log x)²) (log x / c)^{24}` (Mertens' product lower bound from goldbach-lean).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- Rankin weight `s^η / φ(s)`. -/
def rankinF (η : ℝ) (s : ℕ) : ℝ := (s : ℝ) ^ η / (s.totient : ℝ)

theorem rankinF_nonneg (η : ℝ) (s : ℕ) : 0 ≤ rankinF η s :=
  div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)

theorem rankinF_one (η : ℝ) : rankinF η 1 = 1 := by simp [rankinF]

theorem rankinF_mul (η : ℝ) {m n : ℕ} (h : m.Coprime n) :
    rankinF η (m * n) = rankinF η m * rankinF η n := by
  unfold rankinF
  rw [Nat.totient_mul h, Nat.cast_mul, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), div_mul_div_comm]

/-- `f(p^{n+1}) ≤ 2 (p^η/p)^{n+1}`. -/
theorem rankinF_prime_pow_le (η : ℝ) {p : ℕ} (hp : p.Prime) (n : ℕ) :
    rankinF η (p ^ (n + 1)) ≤ 2 * ((p : ℝ) ^ η / p) ^ (n + 1) := by
  unfold rankinF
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
theorem rankin_ratio_le {η : ℝ} (hη2 : η ≤ 1 / 2) {p : ℕ} (hp : p.Prime) :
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

theorem rankin_local_summable {η : ℝ} (hη2 : η ≤ 1 / 2) {p : ℕ} (hp : p.Prime) :
    Summable (fun n : ℕ => rankinF η (p ^ n)) := by
  have hr0 : 0 ≤ (p : ℝ) ^ η / p := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hr1 := rankin_ratio_le hη2 hp
  have hle : ∀ n : ℕ, rankinF η (p ^ n) ≤ 2 * ((p : ℝ) ^ η / p) ^ n := by
    intro n
    cases n with
    | zero => rw [pow_zero, rankinF_one, pow_zero]; norm_num
    | succ n => exact rankinF_prime_pow_le η hp n
  exact Summable.of_nonneg_of_le (fun n => rankinF_nonneg η _) hle
    ((summable_geometric_of_lt_one hr0 (by linarith)).mul_left 2)

/-- Local Euler factor: `∑_n p^{nη}/φ(p^n) ≤ 1 + 24/p` when `η ≤ 1/2` and `η log p ≤ 1`. -/
theorem rankin_local_tsum {η : ℝ} (hη2 : η ≤ 1 / 2) {p : ℕ} (hp : p.Prime)
    (hlog : η * Real.log p ≤ 1) :
    ∑' n : ℕ, rankinF η (p ^ n) ≤ 1 + 24 / p := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (p : ℝ) ^ η / p := ⟨_, rfl⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hr34 : r ≤ 3 / 4 := hr ▸ rankin_ratio_le hη2 hp
  have hA3 : (p : ℝ) ^ η ≤ 3 := by
    rw [Real.rpow_def_of_pos hp0]
    calc Real.exp (Real.log p * η) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr (by linarith [mul_comm (Real.log p) η])
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hrle : r ≤ 3 / p := by rw [hr]; exact div_le_div_of_nonneg_right hA3 hp0.le
  have hs := rankin_local_summable hη2 hp
  rw [hs.tsum_eq_zero_add, pow_zero, rankinF_one]
  have hshift : Summable (fun n : ℕ => rankinF η (p ^ (n + 1))) :=
    (summable_nat_add_iff 1).mpr hs
  have hg1 : Summable (fun n : ℕ => 2 * r * r ^ n) :=
    (summable_geometric_of_lt_one hr0 (by linarith)).mul_left (2 * r)
  have h1 : ∑' n : ℕ, rankinF η (p ^ (n + 1)) ≤ ∑' n : ℕ, 2 * r * r ^ n := by
    refine Summable.tsum_le_tsum (fun n => ?_) hshift hg1
    have := rankinF_prime_pow_le η hp n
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

/-- Rankin: a finite sum of `s^η/φ(s)` over `z`-smooth `s` is at most `∏_{p≤z} (1 + 24/p)`. -/
theorem rankin_smooth_sum_le {η z : ℝ} (hη2 : η ≤ 1 / 2) (hz : 1 ≤ z)
    (hηz : η * Real.log z ≤ 1) (hη : 0 ≤ η)
    (S : Finset ℕ) (hS : ∀ s ∈ S, s ∈ Nat.smoothNumbers (⌊z⌋₊ + 1)) :
    ∑ s ∈ S, rankinF η s ≤ ∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 + 24 / (p : ℝ)) := by
  have hloc : ∀ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), Nat.Prime p ∧ η * Real.log p ≤ 1 := by
    intro p hp
    simp only [Nat.primesBelow, Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨hp.2, le_trans ?_ hηz⟩
    have hpz : (p : ℝ) ≤ z := (Nat.le_floor_iff (by linarith)).mp (by omega)
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hp.2.pos) hpz) hη
  have hsum : HasSum (fun m : (Nat.smoothNumbers (⌊z⌋₊ + 1)) => rankinF η (m : ℕ))
      (∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), ∑' n : ℕ, rankinF η (p ^ n)) :=
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      (f := rankinF η) (rankinF_one η) (fun {m n} h => rankinF_mul η h)
      (fun {p} hp => (rankin_local_summable hη2 hp).norm) (⌊z⌋₊ + 1)).2
  have hind : HasSum ((Nat.smoothNumbers (⌊z⌋₊ + 1)).indicator (rankinF η))
      (∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), ∑' n : ℕ, rankinF η (p ^ n)) :=
    hasSum_subtype_iff_indicator.mp hsum
  have hle : ∑ s ∈ S, (Nat.smoothNumbers (⌊z⌋₊ + 1)).indicator (rankinF η) s ≤
      ∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), ∑' n : ℕ, rankinF η (p ^ n) :=
    sum_le_hasSum S (fun i _ => Set.indicator_nonneg (fun j _ => rankinF_nonneg η j) i) hind
  have hprod : ∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), ∑' n : ℕ, rankinF η (p ^ n) ≤
      ∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 + 24 / (p : ℝ)) :=
    Finset.prod_le_prod (fun p _ => tsum_nonneg (fun n => rankinF_nonneg η _))
      (fun p hp => rankin_local_tsum hη2 (hloc p hp).1 (hloc p hp).2)
  have heq : ∑ s ∈ S, rankinF η s =
      ∑ s ∈ S, (Nat.smoothNumbers (⌊z⌋₊ + 1)).indicator (rankinF η) s :=
    Finset.sum_congr rfl (fun s hs => (Set.indicator_of_mem (hS s hs) _).symm)
  rw [heq]
  exact hle.trans hprod

/-- `∏_{p≤M} (1 + 24/p) ≤ (∏_{p≤M} (1 - 1/p))^{-24}` (Bernoulli). -/
theorem prod_one_add_le_primeProduct_inv (M : ℕ) :
    ∏ p ∈ Nat.primesBelow (M + 1), (1 + 24 / (p : ℝ)) ≤
      (MathlibNt.SieveTheory.MertensTheorem.primeProduct M)⁻¹ ^ 24 := by
  unfold MathlibNt.SieveTheory.MertensTheorem.primeProduct Nat.primesBelow
  rw [← Finset.prod_inv_distrib, ← Finset.prod_pow]
  apply Finset.prod_le_prod
  · intro p _; positivity
  · intro p hp
    rw [Finset.mem_filter] at hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.2.two_le
    have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (p : ℝ) ≠ 0 := by linarith
    have hpos : 0 < 1 / ((p : ℝ) - 1) := div_pos one_pos (by linarith)
    have hb := one_add_mul_le_pow (a := 1 / ((p : ℝ) - 1)) (by linarith) 24
    have e1 : (1 - 1 / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
      rw [one_sub_div h2, inv_div]
    have e2 : 1 + 1 / ((p : ℝ) - 1) = (p : ℝ) / ((p : ℝ) - 1) := by
      rw [eq_div_iff h1, add_mul, div_mul_cancel₀ _ h1]; ring
    rw [e1, ← e2]
    refine le_trans ?_ hb
    push_cast
    have : 24 / (p : ℝ) ≤ 24 / ((p : ℝ) - 1) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
    rw [mul_one_div]
    linarith

end

end Goldbach1745928.V7.Lichtman
