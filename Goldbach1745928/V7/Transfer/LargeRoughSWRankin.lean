import Goldbach1745928.V7.Transfer.LargeRoughSWRankinLocal
import MathlibNt.SieveTheory.Arithmetic.MertensTheorem

/-!
# `lem:rough-sw` helpers: Rankin's bound for the tail of `D`-smooth numbers

For `D` whose primes are `≤ z` or divide `d`,
`∑_{Y<b≤R, b D-smooth} 1/b ≤ Y^{-η} ∏_{p≤z}(1+24/p) · 7^{ω(d)}`.
-/

namespace Goldbach1745928.V7.Transfer.RoughSW

open Finset Real

noncomputable section

/-- The Rankin function restricted to `T`-smooth integers. -/
def rkT (η : ℝ) (T : Finset ℕ) (b : ℕ) : ℝ := if b.primeFactors ⊆ T then rkF η b else 0

theorem rkT_le (η : ℝ) (T : Finset ℕ) (b : ℕ) : rkT η T b ≤ rkF η b := by
  unfold rkT; split_ifs
  · exact le_rfl
  · exact rkF_nonneg η b

theorem rkT_nonneg (η : ℝ) (T : Finset ℕ) (b : ℕ) : 0 ≤ rkT η T b := by
  unfold rkT; split_ifs
  · exact rkF_nonneg η b
  · exact le_rfl

theorem rkT_mul (η : ℝ) (T : Finset ℕ) {m n : ℕ} (h : m.Coprime n) :
    rkT η T (m * n) = rkT η T m * rkT η T n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at h; subst h; simp [rkT, rkF_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at h; subst h; simp [rkT, rkF_one]
  unfold rkT
  simp only [Nat.primeFactors_mul hm.ne' hn.ne', union_subset_iff, rkF_mul η h]
  split_ifs <;> simp_all

theorem primeFactors_prime_pow_subset {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p ^ n).primeFactors ⊆ {p} := by
  rcases n with _ | n
  · simp
  · rw [Nat.primeFactors_pow _ (by omega), hp.primeFactors]

theorem local_tsum_rkT_not_mem {η : ℝ} {T : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpT : p ∉ T) :
    ∑' n : ℕ, rkT η T (p ^ n) = 1 := by
  rw [tsum_eq_single 0]
  · simp [rkT, rkF_one]
  · intro n hn
    unfold rkT
    rw [if_neg (by rw [Nat.primeFactors_prime_pow hn hp, singleton_subset_iff]; exact hpT)]

theorem local_tsum_rkT_mem {η : ℝ} {T : Finset ℕ} {p : ℕ} (hp : p.Prime) (hpT : p ∈ T) :
    ∑' n : ℕ, rkT η T (p ^ n) = ∑' n : ℕ, rkF η (p ^ n) := by
  congr 1; ext n
  unfold rkT
  rw [if_pos ((primeFactors_prime_pow_subset hp n).trans (singleton_subset_iff.mpr hpT))]

theorem sum_rkF_smooth_le {η : ℝ} (hη2 : η ≤ 1 / 2) (T : Finset ℕ) (R : ℕ) (S : Finset ℕ)
    (hS : ∀ b ∈ S, b ∈ Icc 1 R ∧ b.primeFactors ⊆ T) :
    ∑ b ∈ S, rkF η b ≤ ∏ p ∈ Nat.primesBelow (R + 1), ∑' n : ℕ, rkT η T (p ^ n) := by
  have h1 : rkT η T 1 = 1 := by
    unfold rkT; rw [Nat.primeFactors_one, if_pos (empty_subset _), rkF_one]
  have hloc : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖rkT η T (p ^ n)‖) := by
    intro p hp
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (rk_local_summable hη2 hp)
    rw [Real.norm_of_nonneg (rkT_nonneg _ _ _)]
    exact rkT_le _ _ _
  have hsum : HasSum (fun m : (Nat.smoothNumbers (R + 1)) => rkT η T (m : ℕ))
      (∏ p ∈ Nat.primesBelow (R + 1), ∑' n : ℕ, rkT η T (p ^ n)) :=
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
      (f := rkT η T) h1 (fun {m n} h => rkT_mul η T h) hloc (R + 1)).2
  have hind : HasSum ((Nat.smoothNumbers (R + 1)).indicator (rkT η T))
      (∏ p ∈ Nat.primesBelow (R + 1), ∑' n : ℕ, rkT η T (p ^ n)) :=
    hasSum_subtype_iff_indicator.mp hsum
  have hle : ∑ s ∈ S, (Nat.smoothNumbers (R + 1)).indicator (rkT η T) s ≤
      ∏ p ∈ Nat.primesBelow (R + 1), ∑' n : ℕ, rkT η T (p ^ n) :=
    sum_le_hasSum S
      (fun i _ => Set.indicator_nonneg (fun j _ => rkT_nonneg η T j) i) hind
  refine le_trans (le_of_eq ?_) hle
  refine sum_congr rfl (fun b hb => ?_)
  obtain ⟨hbR, hbT⟩ := hS b hb
  rw [mem_Icc] at hbR
  have hsm : b ∈ Nat.smoothNumbers (R + 1) := by
    rw [Nat.mem_smoothNumbers']
    intro p _ hpd
    have := Nat.le_of_dvd (by omega) hpd
    omega
  rw [Set.indicator_of_mem hsm]
  simp [rkT, hbT]

theorem prod_local_le {η z : ℝ} (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2) (hz : 1 ≤ z)
    (hηz : η * Real.log z ≤ 1) {T : Finset ℕ} {d : ℕ}
    (hT : T ⊆ Nat.primesBelow (⌊z⌋₊ + 1) ∪ d.primeFactors) (R : ℕ) :
    ∏ p ∈ Nat.primesBelow (R + 1), ∑' n : ℕ, rkT η T (p ^ n) ≤
      (∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 + 24 / (p : ℝ))) * 7 ^ #d.primeFactors := by
  set A := Nat.primesBelow (⌊z⌋₊ + 1)
  set B := d.primeFactors
  set g1 : ℕ → ℝ := fun p => if p ∈ A then 1 + 24 / (p : ℝ) else 1
  set g2 : ℕ → ℝ := fun p => if p ∈ B then 7 else 1
  have hg1 : ∀ p, 1 ≤ g1 p := by
    intro p; simp only [g1]; split_ifs
    · have : (0 : ℝ) ≤ 24 / p := by positivity
      linarith
    · exact le_rfl
  have hg2 : ∀ p, 1 ≤ g2 p := by
    intro p; simp only [g2]; split_ifs <;> norm_num
  have step : ∀ p ∈ Nat.primesBelow (R + 1), ∑' n : ℕ, rkT η T (p ^ n) ≤ g1 p * g2 p := by
    intro p hp
    have hpp : p.Prime := (Nat.mem_primesBelow.mp hp).2
    by_cases hpT : p ∈ T
    · rw [local_tsum_rkT_mem hpp hpT]
      by_cases hpA : p ∈ A
      · have hpz : (p : ℝ) ≤ z := by
          have := (Nat.mem_primesBelow.mp hpA).1
          exact (Nat.le_floor_iff (by linarith)).mp (by omega)
        have hlog : η * Real.log p ≤ 1 :=
          le_trans (mul_le_mul_of_nonneg_left
            (Real.log_le_log (by exact_mod_cast hpp.pos) hpz) hη0) hηz
        have := rk_local_tsum hη2 hpp hlog
        have h1 : g1 p = 1 + 24 / (p : ℝ) := by simp [g1, hpA]
        rw [h1]
        have : (0 : ℝ) ≤ 1 + 24 / p := by positivity
        nlinarith [hg2 p]
      · have hpB : p ∈ B := by
          rcases mem_union.mp (hT hpT) with h | h
          · exact absurd h hpA
          · exact h
        have h1 : g1 p = 1 := by simp [g1, hpA]
        have h2 : g2 p = 7 := by simp [g2, hpB]
        rw [h1, h2, one_mul]
        exact rk_local_tsum_le_seven hη2 hpp
    · rw [local_tsum_rkT_not_mem hpp hpT]
      nlinarith [hg1 p, hg2 p]
  refine (prod_le_prod (fun p _ => tsum_nonneg (fun n => rkT_nonneg η T _)) step).trans ?_
  rw [prod_mul_distrib]
  have e1 : ∏ p ∈ Nat.primesBelow (R + 1), g1 p ≤ ∏ p ∈ A, (1 + 24 / (p : ℝ)) := by
    simp only [g1]
    rw [prod_ite_mem]
    refine prod_le_prod_of_subset_of_one_le inter_subset_right (fun p _ => by positivity) (fun p _ _ => ?_)
    have : (0 : ℝ) ≤ 24 / p := by positivity
    linarith
  have e2 : ∏ p ∈ Nat.primesBelow (R + 1), g2 p ≤ 7 ^ #B := by
    simp only [g2]
    rw [prod_ite_mem, ← prod_const]
    exact prod_le_prod_of_subset_of_one_le inter_subset_right (fun p _ => by norm_num) (fun p _ _ => by norm_num)
  exact mul_le_mul e1 e2 (prod_nonneg (fun p _ => by linarith [hg2 p]))
    (prod_nonneg (fun p _ => by positivity))

/-- **Rankin tail**: `∑_{Y<b≤R, b D-smooth} 1/b ≤ Y^{-η} ∏_{p≤z}(1+24/p) 7^{ω(d)}`. -/
theorem rankin_tail {η z Y : ℝ} (hη0 : 0 ≤ η) (hη2 : η ≤ 1 / 2) (hz : 1 ≤ z)
    (hηz : η * Real.log z ≤ 1) (hY : 0 < Y) {d D : ℕ}
    (hD : D.primeFactors ⊆ Nat.primesBelow (⌊z⌋₊ + 1) ∪ d.primeFactors) (R : ℕ) :
    ∑ b ∈ Icc 1 R with b.primeFactors ⊆ D.primeFactors ∧ Y < ((b : ℕ) : ℝ), (1 / (b : ℝ)) ≤
      (Y ^ η)⁻¹ * ((∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 + 24 / (p : ℝ))) *
        7 ^ #d.primeFactors) := by
  set S := {b ∈ Icc 1 R | b.primeFactors ⊆ D.primeFactors ∧ Y < ((b : ℕ) : ℝ)}
  have hYη : 0 < Y ^ η := Real.rpow_pos_of_pos hY η
  have each : ∀ b ∈ S, 1 / (b : ℝ) ≤ (Y ^ η)⁻¹ * rkF η b := by
    intro b hb
    simp only [S, mem_filter, mem_Icc] at hb
    have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    have hφ0 : (0 : ℝ) < b.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hφb : (b.totient : ℝ) ≤ b := by exact_mod_cast Nat.totient_le b
    have hYb : Y ^ η ≤ (b : ℝ) ^ η := Real.rpow_le_rpow hY.le hb.2.2.le hη0
    unfold rkF
    rw [div_le_iff₀ hb0, inv_mul_eq_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
      le_div_iff₀ hYη, one_mul]
    rw [le_div_iff₀ hφ0]
    calc Y ^ η * (b.totient : ℝ) ≤ (b : ℝ) ^ η * b :=
          mul_le_mul hYb hφb (by positivity) (by positivity)
      _ = (b : ℝ) ^ η * b := rfl
  calc ∑ b ∈ S, (1 / (b : ℝ)) ≤ ∑ b ∈ S, (Y ^ η)⁻¹ * rkF η b := sum_le_sum each
    _ = (Y ^ η)⁻¹ * ∑ b ∈ S, rkF η b := (mul_sum _ _ _).symm
    _ ≤ (Y ^ η)⁻¹ * ∏ p ∈ Nat.primesBelow (R + 1), ∑' n : ℕ, rkT η D.primeFactors (p ^ n) := by
        refine mul_le_mul_of_nonneg_left (sum_rkF_smooth_le hη2 _ R S (fun b hb => ?_))
          (by positivity)
        simp only [S, mem_filter] at hb
        exact ⟨hb.1, hb.2.1⟩
    _ ≤ _ := mul_le_mul_of_nonneg_left (prod_local_le hη0 hη2 hz hηz hD R) (by positivity)

/-- `∏_{p≤M} (1 + 24/p) ≤ (∏_{p≤M} (1 - 1/p))^{-24}` (Bernoulli). -/
theorem prod_one_add_le_primeProduct_inv' (M : ℕ) :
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
    have hb := one_add_mul_le_pow (a := 1 / ((p : ℝ) - 1)) (by
      have : 0 < 1 / ((p : ℝ) - 1) := div_pos one_pos (by linarith)
      linarith) 24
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

/-- Mertens: `∏_{p≤z}(1+24/p) ≤ (log z / c)^{24}`. -/
theorem prod_24_le_log : ∃ c : ℝ, 0 < c ∧ ∀ z : ℝ, 3 ≤ z →
    ∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 + 24 / (p : ℝ)) ≤ (Real.log z / c) ^ 24 := by
  obtain ⟨cpp, hcpp, hP⟩ := MathlibNt.SieveTheory.MertensTheorem.primeProduct_lower_bound
  refine ⟨cpp, hcpp, fun z hz => ?_⟩
  have hm : 3 ≤ ⌊z⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have hm' : (3 : ℝ) ≤ ⌊z⌋₊ := by exact_mod_cast hm
  have hlogm : 0 < Real.log ⌊z⌋₊ := Real.log_pos (by linarith)
  have h1 := hP _ hm
  have hpos : 0 < MathlibNt.SieveTheory.MertensTheorem.primeProduct ⌊z⌋₊ :=
    lt_of_lt_of_le (div_pos hcpp hlogm) h1
  refine (prod_one_add_le_primeProduct_inv' _).trans ?_
  refine pow_le_pow_left₀ (by positivity) ?_ 24
  rw [inv_le_comm₀ hpos (div_pos (lt_of_lt_of_le hlogm
    (Real.log_le_log (by linarith) (Nat.floor_le (by linarith)))) hcpp)]
  refine le_trans ?_ h1
  rw [inv_div]
  exact div_le_div_of_nonneg_left hcpp.le hlogm
    (Real.log_le_log (by linarith) (Nat.floor_le (by linarith)))

/-- `7^{ω(d)} ≤ τ(d)^3`. -/
theorem seven_pow_le_card_divisors {d : ℕ} (hd : d ≠ 0) :
    (7 : ℝ) ^ #d.primeFactors ≤ (#d.divisors : ℝ) ^ 3 := by
  have h2 : 2 ^ #d.primeFactors ≤ #d.divisors := by
    rw [Nat.card_divisors hd, ← prod_const]
    refine prod_le_prod' (fun p hp => ?_)
    have : d.factorization p ≠ 0 := by
      rw [← Finsupp.mem_support_iff, Nat.support_factorization]; exact hp
    omega
  have h2' : (2 : ℝ) ^ #d.primeFactors ≤ #d.divisors := by exact_mod_cast h2
  calc (7 : ℝ) ^ #d.primeFactors ≤ 8 ^ #d.primeFactors :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((2 : ℝ) ^ #d.primeFactors) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    _ ≤ (#d.divisors : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h2' 3

end

end Goldbach1745928.V7.Transfer.RoughSW
