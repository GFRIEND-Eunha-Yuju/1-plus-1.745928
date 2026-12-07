import Goldbach1745928.V7.Lichtman.DispersionAbel
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvrySievedReciprocal
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMainTerm

/-!
# Lemma 4.7 (Weil route): `n/φ(n) = ∑_{t ∣ n} μ(t)²/φ(t)`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real ArithmeticFunction

noncomputable section

/-- `t ↦ μ(t)²/φ(t)` as an arithmetic function. -/
def muSqDivPhi : ArithmeticFunction ℝ :=
  ⟨fun t => ((moebius t : ℝ)) ^ 2 / (t.totient : ℝ), by simp⟩

/-- `n ↦ n/φ(n)`. -/
def idDivPhi : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ) / (n.totient : ℝ), by simp⟩

theorem muSqDivPhi_apply (t : ℕ) : muSqDivPhi t = ((moebius t : ℝ)) ^ 2 / (t.totient : ℝ) := rfl

theorem idDivPhi_apply (n : ℕ) : idDivPhi n = (n : ℝ) / (n.totient : ℝ) := rfl

theorem isMultiplicative_muSqDivPhi : muSqDivPhi.IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [muSqDivPhi_apply], fun {m n} _ _ hmn => ?_⟩
  simp only [muSqDivPhi_apply, Nat.totient_mul hmn,
    isMultiplicative_moebius.map_mul_of_coprime hmn]
  push_cast; rw [mul_pow, mul_div_mul_comm]

theorem isMultiplicative_idDivPhi : idDivPhi.IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [idDivPhi_apply], fun {m n} _ _ hmn => ?_⟩
  simp only [idDivPhi_apply, Nat.totient_mul hmn]
  push_cast; rw [mul_div_mul_comm]

theorem idDivPhi_eq : idDivPhi = muSqDivPhi * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) := by
  refine (IsMultiplicative.eq_iff_eq_on_prime_powers _ isMultiplicative_idDivPhi _
    (isMultiplicative_muSqDivPhi.mul isMultiplicative_zeta.natCast)).mpr fun p i hp => ?_
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · simp [idDivPhi_apply, muSqDivPhi_apply]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [Finset.sum_eq_add 0 1 (by norm_num) (fun c _ hc => ?_) (fun h => by simp at h)
    (fun h => by simp at h; omega)]
  · rw [idDivPhi_apply, muSqDivPhi_apply, muSqDivPhi_apply, Nat.totient_prime_pow hp hi]
    simp only [pow_zero, ArithmeticFunction.moebius_apply_one, pow_one,
      ArithmeticFunction.moebius_apply_prime hp, Nat.totient_one, Nat.totient_prime hp]
    have hpc : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hp.one_lt.le]; simp
    push_cast
    rw [hpc]
    have h0 : (p : ℝ) - 1 ≠ 0 := by linarith
    have h1 : (p : ℝ) ^ (i - 1) ≠ 0 := by positivity
    have h2 : (p : ℝ) ^ i = p ^ (i - 1) * p := by
      rw [← pow_succ]; congr 1; omega
    rw [h2]; field_simp; ring
  · rw [muSqDivPhi_apply, ArithmeticFunction.moebius_apply_prime_pow hp hc.1]
    simp [hc.2]

/-- **`n/φ(n) = ∑_{t ∣ n} μ(t)²/φ(t)`.** -/
theorem div_totient_eq_sum (n : ℕ) :
    (n : ℝ) / (n.totient : ℝ) = ∑ t ∈ n.divisors, ((moebius t : ℝ)) ^ 2 / (t.totient : ℝ) := by
  have := congrArg (fun f : ArithmeticFunction ℝ => f n) idDivPhi_eq
  simp only [coe_mul_zeta_apply] at this
  simpa [idDivPhi_apply, muSqDivPhi_apply] using this

theorem dvd_mul_iff_div_gcd {t q k : ℕ} (ht : 0 < t) : t ∣ q * k ↔ t / t.gcd k ∣ q := by
  have hg : 0 < t.gcd k := Nat.gcd_pos_of_pos_left _ ht
  have hcop := Nat.coprime_div_gcd_div_gcd (m := t) (n := k) hg
  obtain ⟨t', ht'⟩ : t.gcd k ∣ t := Nat.gcd_dvd_left t k
  obtain ⟨k', hk⟩ : t.gcd k ∣ k := Nat.gcd_dvd_right _ k
  generalize t.gcd k = g at *
  subst ht' hk
  rw [Nat.mul_div_cancel_left _ hg, Nat.mul_div_cancel_left _ hg] at hcop
  rw [Nat.mul_div_cancel_left _ hg, show q * (g * k') = g * (q * k') by ring,
    Nat.mul_dvd_mul_iff_left hg]
  exact ⟨hcop.dvd_of_dvd_mul_right, fun h => Nat.dvd_mul_right_of_dvd h _⟩

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

/-- The arithmetic factor of the `q`-sum: `1_{(q,A)=1} (qk/φ(qk)) e(D \overline{q}/n)`. -/
def fArith (n : ℕ) [NeZero n] (D : ℤ) (A k q : ℕ) : ℂ :=
  if q.Coprime A then (((q * k : ℕ) : ℝ) / ((q * k).totient : ℝ) : ℂ) * reciprocalPhase n D q
  else 0

/-- Möbius expansion of the sieved, `v ∣ q` restricted reciprocal sum. -/
theorem inner_moebius (n : ℕ) [NeZero n] (D : ℤ) (A v m u : ℕ) (hA : A ≠ 0) :
    ∑ q ∈ Ioc m u, (if v ∣ q then (if q.Coprime A then reciprocalPhase n D q else 0) else 0) =
      ∑ e ∈ A.divisors, (moebius e : ℂ) *
        reciprocalDivisorInterval n D 0 1 (e.lcm v) (m + 1) u := by
  have hind (q : ℕ) :
      (if q.Coprime A then (1 : ℂ) else 0) =
        ∑ e ∈ A.divisors, if e ∣ q then (moebius e : ℂ) else 0 := by
    have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (coprime_indicator_eq_moebius hA q)
    simpa only [Complex.ofReal_sum, apply_ite, Complex.ofReal_one, Complex.ofReal_zero,
      Complex.ofReal_intCast] using h
  unfold reciprocalDivisorInterval
  rw [Finset.Icc_add_one_left_eq_Ioc]
  calc _ = ∑ q ∈ Ioc m u, (∑ e ∈ A.divisors, if e ∣ q then (moebius e : ℂ) else 0) *
        (if v ∣ q then reciprocalPhase n D q else 0) := by
        apply Finset.sum_congr rfl
        intro q _
        rw [← hind]
        split_ifs <;> simp
    _ = _ := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      simp only [Nat.mod_one, Nat.lcm_dvd_iff, true_and]
      split_ifs <;> simp_all

/-- Weil bound for one divisor-restricted reciprocal sum (goldbach-lean). -/
theorem rdi_bound {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (_ : NeZero n) (D : ℤ)
    (L m u : ℕ), 0 < L →
    ‖reciprocalDivisorInterval n D 0 1 L (m + 1) u‖ ≤
      C * (1 + ((u : ℝ) + 1) / n) * Real.sqrt (n.gcd D.natAbs) * (n : ℝ) ^ (1 / 2 + δ : ℝ) := by
  obtain ⟨C, hC, hb⟩ := reciprocalDivisorInterval_fouvry hδ
  refine ⟨C, hC, fun n hn D L m u hL => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  by_cases hc : L.Coprime n
  · refine (hb n hn D 0 1 L (m + 1) u one_pos (Nat.coprime_one_left n) hL hc
      (Nat.coprime_one_right L)).trans ?_
    gcongr C * (1 + ?_) * _ * _
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hU : (((u - (m + 1) + 1 : ℕ)) : ℝ) ≤ u + 1 := by
      have : u - (m + 1) + 1 ≤ u + 1 := by omega
      exact_mod_cast this
    calc (((u - (m + 1) + 1 : ℕ)) : ℝ) / ((L : ℝ) * ((1 : ℕ) : ℝ) * n)
        ≤ ((u : ℝ) + 1) / ((L : ℝ) * ((1 : ℕ) : ℝ) * n) := by gcongr
      _ ≤ ((u : ℝ) + 1) / n := by
        apply div_le_div_of_nonneg_left (by positivity) hn0
        simp only [Nat.cast_one, mul_one]; nlinarith
  · rw [reciprocalDivisorInterval_eq_zero_of_not_coprime_modulus n D 0 1 L (m + 1) u hc,
      norm_zero]
    have : 0 ≤ 1 + ((u : ℝ) + 1) / n := by positivity
    positivity

theorem fArith_eq_sum (n : ℕ) [NeZero n] (D : ℤ) (A k m u q : ℕ) (hk : 0 < k)
    (hq : q ∈ Ioc m u) :
    fArith n D A k q = ∑ t ∈ Icc 1 (u * k),
      (((moebius t : ℝ) ^ 2 / (t.totient : ℝ) : ℝ) : ℂ) *
        (if t ∣ q * k then (if q.Coprime A then reciprocalPhase n D q else 0) else 0) := by
  have hq' := Finset.mem_Ioc.mp hq
  have hqk : q * k ≠ 0 := Nat.mul_ne_zero (by omega) hk.ne'
  have hset : (Icc 1 (u * k)).filter (· ∣ q * k) = (q * k).divisors := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h⟩; exact ⟨h, hqk⟩
    · rintro ⟨h, -⟩
      refine ⟨⟨Nat.pos_of_dvd_of_pos h (by positivity), (Nat.le_of_dvd (by positivity) h).trans
        (Nat.mul_le_mul_right _ hq'.2)⟩, h⟩
  unfold fArith
  split_ifs with hc
  · rw [← Complex.ofReal_div, div_totient_eq_sum, ← hset, Finset.sum_filter, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro t _; split_ifs <;> simp
  · simp

/-- **Partial sums of the arithmetic factor** (Weil via goldbach-lean). -/
theorem fArith_partial_bound {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (_ : NeZero n) (D : ℤ) (A k m u : ℕ), A ≠ 0 → 0 < k →
    ‖∑ q ∈ Ioc m u, fArith n D A k q‖ ≤
      (∑ t ∈ Icc 1 (u * k), 1 / (t.totient : ℝ)) * (A.divisors.card : ℝ) *
        (C * (1 + ((u : ℝ) + 1) / n) * Real.sqrt (n.gcd D.natAbs) *
          (n : ℝ) ^ (1 / 2 + δ : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := rdi_bound hδ
  refine ⟨C, hC, fun n hn D A k m u hA hk => ?_⟩
  set Bd := C * (1 + ((u : ℝ) + 1) / n) * Real.sqrt (n.gcd D.natAbs) * (n : ℝ) ^ (1 / 2 + δ : ℝ)
  rw [Finset.sum_congr rfl (fun q hq => fArith_eq_sum n D A k m u q hk hq), Finset.sum_comm]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro t ht
  have ht0 : 0 < t := (Finset.mem_Icc.mp ht).1
  rw [← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hw : |(moebius t : ℝ) ^ 2 / (t.totient : ℝ)| ≤ 1 / (t.totient : ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := ArithmeticFunction.abs_moebius_le_one (n := t)
    have h2 : ((moebius t : ℤ) : ℝ) ^ 2 = |((moebius t : ℤ) : ℝ)| ^ 2 := (sq_abs _).symm
    rw [h2]
    have : |((moebius t : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast this
    nlinarith [abs_nonneg ((moebius t : ℤ) : ℝ)]
  rw [mul_assoc]
  apply mul_le_mul hw _ (norm_nonneg _) (by positivity)
  have hv : 0 < t / t.gcd k :=
    Nat.div_pos (Nat.le_of_dvd ht0 (Nat.gcd_dvd_left t k)) (Nat.gcd_pos_of_pos_left _ ht0)
  have e : ∑ q ∈ Ioc m u, (if t ∣ q * k then (if q.Coprime A then reciprocalPhase n D q else 0)
      else 0) = ∑ q ∈ Ioc m u, (if t / t.gcd k ∣ q then
        (if q.Coprime A then reciprocalPhase n D q else 0) else 0) := by
    apply Finset.sum_congr rfl; intro q _
    rw [if_congr (dvd_mul_iff_div_gcd ht0) rfl rfl]
  rw [e, inner_moebius n D A _ m u hA]
  have hterm : ∀ e ∈ A.divisors, ‖(moebius e : ℂ) *
      reciprocalDivisorInterval n D 0 1 (e.lcm (t / t.gcd k)) (m + 1) u‖ ≤ Bd := by
    intro e he
    rw [norm_mul]
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    have hμ : ‖(moebius e : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have := hb n hn D (e.lcm (t / t.gcd k)) m u (Nat.lcm_pos he0 hv)
    calc ‖(moebius e : ℂ)‖ * ‖reciprocalDivisorInterval n D 0 1 (e.lcm (t / t.gcd k)) (m + 1) u‖
        ≤ 1 * Bd := mul_le_mul hμ this (norm_nonneg _) zero_le_one
      _ = Bd := one_mul _
  calc _ ≤ ∑ e ∈ A.divisors, ‖(moebius e : ℂ) *
      reciprocalDivisorInterval n D 0 1 (e.lcm (t / t.gcd k)) (m + 1) u‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ A.divisors, Bd := Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

-- PLACEHOLDER_G
end

end Goldbach1745928.V7.Lichtman
