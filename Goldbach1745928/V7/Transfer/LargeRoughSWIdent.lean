import Goldbach1745928.V7.Lichtman.Prop52Statement

/-!
# `lem:rough-sw` helpers: roughness as coprimality, and the two divisor identities

* `1_{(n,D)=1} = ∑_{b ∣ n} 1_{b ∣ D} μ(b)`;
* `μ(n) 1_{(n,D)=1} = ∑_{b ∣ n} 1_{p ∣ b ⇒ p ∣ D} μ(n/b)` (restricted Möbius identity).
-/

open Finset
open scoped ArithmeticFunction.Moebius

set_option linter.unusedSimpArgs false

namespace Goldbach1745928.V7.Transfer.RoughSW

open Goldbach1745928.V7.Lichtman

theorem rough_iff_coprime_primorial {z : ℝ} (hz : 0 ≤ z) (n : ℕ) :
    AllPrimeFactorsGt z n ↔ n.Coprime (primorial ⌊z⌋₊) := by
  unfold AllPrimeFactorsGt primorial
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp
    rw [mem_filter, mem_range] at hp
    rw [Nat.coprime_comm, hp.2.coprime_iff_not_dvd]
    intro hdvd
    have := h p hp.2 hdvd
    have hle : (p : ℝ) ≤ z := (Nat.le_floor_iff hz).mp (by omega)
    linarith
  · intro h p hp hdvd
    by_contra hcon
    push Not at hcon
    have hmem : p ∈ filter Nat.Prime (range (⌊z⌋₊ + 1)) := by
      rw [mem_filter, mem_range]
      exact ⟨by have := Nat.le_floor hcon; omega, hp⟩
    have := h p hmem
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd] at this
    exact this hdvd

theorem primeFactors_primorial_subset (m : ℕ) :
    (primorial m).primeFactors ⊆ Nat.primesBelow (m + 1) := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  rw [Nat.primesBelow, mem_filter, mem_range]
  refine ⟨?_, hpp⟩
  by_contra hcon
  have hz : (0 : ℝ) ≤ m := by positivity
  have h := (rough_iff_coprime_primorial hz p).mp (by
    intro p' hp' hd
    have := (Nat.prime_dvd_prime_iff_eq hp' hpp).mp hd
    subst this
    have : m < p' := by omega
    exact_mod_cast this)
  rw [Nat.floor_natCast] at h
  exact hpp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd h hdvd)

theorem sum_divisors_moebius_real (m : ℕ) :
    ∑ b ∈ m.divisors, (μ b : ℝ) = if m = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f m) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have : ((∑ b ∈ m.divisors, μ b : ℤ) : ℝ) = ((if m = 1 then 1 else 0 : ℤ) : ℝ) := by rw [h]
  push_cast at this
  rw [this]

/-- `1_{(n,D)=1} = ∑_{b ∣ n} 1_{b ∣ D} μ(b) · 1`. -/
theorem ident_one {n D : ℕ} (hn : n ≠ 0) :
    (if n.Coprime D then (1 : ℝ) else 0) =
      ∑ b ∈ n.divisors, (if b ∣ D then (μ b : ℝ) else 0) * 1 := by
  simp only [mul_one]
  rw [← sum_filter]
  have : {b ∈ n.divisors | b ∣ D} = (n.gcd D).divisors := by
    ext b
    simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    have : n.gcd D ≠ 0 := (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)).ne'
    tauto
  rw [this, sum_divisors_moebius_real]


/-- Indicator of `T`-smooth positive integers (all prime factors in `T`). -/
def smoothInd (T : Finset ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≠ 0 ∧ n.primeFactors ⊆ T then 1 else 0, by simp⟩

/-- `μ(n) 1_{(n,D)=1}`. -/
def coprMob (D : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n.Coprime D then μ n else 0, by simp⟩

theorem smoothInd_apply (T : Finset ℕ) (n : ℕ) :
    smoothInd T n = if n ≠ 0 ∧ n.primeFactors ⊆ T then 1 else 0 := rfl

theorem coprMob_apply (D n : ℕ) : coprMob D n = if n.Coprime D then μ n else 0 := rfl

theorem smoothInd_mult (T : Finset ℕ) : (smoothInd T).IsMultiplicative := by
  refine ⟨by simp [smoothInd_apply], fun {m n} h => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.coprime_zero_left] at h; subst h; simp [smoothInd_apply]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.coprime_zero_right] at h; subst h; simp [smoothInd_apply]
  simp only [smoothInd_apply, Nat.primeFactors_mul hm.ne' hn.ne', union_subset_iff,
    ne_eq, mul_eq_zero, hm.ne', hn.ne', or_self, not_false_eq_true, true_and]
  split_ifs <;> simp_all

theorem coprMob_mult (D : ℕ) : (coprMob D).IsMultiplicative := by
  refine ⟨by simp [coprMob_apply], fun {m n} h => ?_⟩
  simp only [coprMob_apply, Nat.coprime_mul_iff_left,
    ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h]
  split_ifs <;> simp_all

theorem moebius_mul_smoothInd {D : ℕ} (hD : D ≠ 0) :
    (μ : ArithmeticFunction ℤ) * smoothInd D.primeFactors = coprMob D := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    (ArithmeticFunction.isMultiplicative_moebius.mul (smoothInd_mult _)) _
    (coprMob_mult D)).mpr (fun p i hp => ?_)
  rw [ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => μ a * smoothInd D.primeFactors b),
    Nat.sum_divisors_prime_pow hp]
  have hmem : p ∈ D.primeFactors ↔ p ∣ D := by
    simp [Nat.mem_primeFactors, hp, hD]
  rcases i with _ | k
  · simp [smoothInd_apply, coprMob_apply]
  rw [sum_range_succ', sum_range_succ']
  have hzero : ∀ j ∈ range k, μ (p ^ (j + 1 + 1)) *
      smoothInd D.primeFactors (p ^ (k + 1) / p ^ (j + 1 + 1)) = 0 := by
    intro j _
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (by omega)]
    simp
  rw [sum_eq_zero hzero, zero_add]
  have hdiv : p ^ (k + 1) / p ^ (0 + 1) = p ^ k := by
    rw [zero_add, pow_one, pow_succ, Nat.mul_div_cancel _ hp.pos]
  rw [hdiv, pow_zero, Nat.div_one, zero_add, pow_one,
    ArithmeticFunction.moebius_apply_prime hp, ArithmeticFunction.moebius_apply_one]
  have hpk : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
  have e1 : (p ^ (k + 1)).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
  have e2 : (p ^ (k + 1)).Coprime D ↔ ¬ p ∣ D := by
    rw [Nat.coprime_pow_left_iff (by omega), hp.coprime_iff_not_dvd]
  have e3 := ArithmeticFunction.moebius_apply_prime_pow hp (k := k + 1) (by omega)
  rw [smoothInd_apply, smoothInd_apply, coprMob_apply, e3]
  rcases k with _ | k
  · by_cases h : p ∣ D <;> simp [h, hmem, e1, e2, hp.primeFactors, hp.coprime_iff_not_dvd, hp.ne_zero]
  · have e4 : (p ^ (k + 1)).primeFactors = {p} := Nat.primeFactors_prime_pow (by omega) hp
    have hpk' : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hp.ne_zero
    by_cases h : p ∣ D <;> simp [h, hmem, e1, e2, e4, hpk', hp.ne_zero]

/-- Restricted Möbius identity: `μ(n) 1_{(n,D)=1} = ∑_{b ∣ n, b D-smooth} μ(n/b)`. -/
theorem ident_mob {n D : ℕ} (hD : D ≠ 0) :
    (if n.Coprime D then (μ n : ℝ) else 0) =
      ∑ b ∈ n.divisors, (if b.primeFactors ⊆ D.primeFactors then (1 : ℝ) else 0) *
        (μ (n / b) : ℝ) := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) (moebius_mul_smoothInd hD)
  rw [mul_comm, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun a b => smoothInd D.primeFactors a * μ b)] at h
  have h' := congrArg (fun t : ℤ => (t : ℝ)) h
  simp only [coprMob_apply, push_cast] at h'
  rw [← h']
  refine sum_congr rfl (fun b hb => ?_)
  have hb0 : b ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hb)
  simp [smoothInd_apply, hb0]

end Goldbach1745928.V7.Transfer.RoughSW
