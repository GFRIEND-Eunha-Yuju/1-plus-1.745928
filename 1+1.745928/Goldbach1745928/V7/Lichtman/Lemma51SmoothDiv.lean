import Goldbach1745928.V7.Spectral.Statements

/-!
# `#{n ≤ M : n ∣ a^∞} ≪_η (|a| M)^η` (Rankin + Euler product)
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real Goldbach1745928.V7.Spectral

noncomputable section

theorem sum_rpow_neg_smoothDivisors_le {a : ℤ} {σ : ℝ} (hσ : 0 < σ) (M : ℝ) :
    ∑ n ∈ smoothDivisors a M, (n : ℝ) ^ (-σ) ≤
      ∏ p ∈ a.natAbs.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  set f : ℕ → ℝ := fun n => (n : ℝ) ^ (-σ)
  have hf1 : f 1 = 1 := by simp [f]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → f (m * n) = f m * f n := by
    intro m n _
    simp only [f, Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpow : ∀ {p : ℕ}, p.Prime → ∀ n : ℕ, f (p ^ n) = ((p : ℝ) ^ (-σ)) ^ n := by
    intro p _ n
    simp only [f, Nat.cast_pow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm,
      Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
  have hlt : ∀ {p : ℕ}, p.Prime → (p : ℝ) ^ (-σ) < 1 := by
    intro p hp
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    exact Real.rpow_lt_one_of_one_lt_of_neg this (by linarith)
  have hnn : ∀ p : ℕ, 0 ≤ (p : ℝ) ^ (-σ) := fun p => by positivity
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖f (p ^ n)‖) := by
    intro p hp
    simp_rw [hpow hp, norm_pow, Real.norm_of_nonneg (hnn p)]
    exact summable_geometric_of_lt_one (hnn p) (hlt hp)
  obtain ⟨s, hs⟩ : ∃ s, s = a.natAbs.primeFactors := ⟨_, rfl⟩
  rw [← hs]
  have hS : HasSum (fun m : Nat.factoredNumbers s => f m)
      (∏ p ∈ s with p.Prime, ∑' n : ℕ, f (p ^ n)) :=
    (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      (f := f) hf1 hmul hsum s).2
  have hind : HasSum ((Nat.factoredNumbers s).indicator f)
      (∏ p ∈ s with p.Prime, ∑' n : ℕ, f (p ^ n)) :=
    hasSum_subtype_iff_indicator.mp hS
  have hsub : ∀ n ∈ smoothDivisors a M, n ∈ Nat.factoredNumbers s := by
    intro n hn
    unfold smoothDivisors at hn
    obtain ⟨hn1, hns⟩ := Finset.mem_filter.mp hn
    rw [Nat.mem_factoredNumbers]
    refine ⟨by have := (Finset.mem_Icc.mp hn1).1; omega, fun p hp => hs ▸ hns ?_⟩
    exact Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp
  have hle := sum_le_hasSum (smoothDivisors a M)
    (fun i _ => Set.indicator_nonneg (fun j _ => hnn j) i) hind
  have heq : ∑ n ∈ smoothDivisors a M, f n =
      ∑ n ∈ smoothDivisors a M, (Nat.factoredNumbers s).indicator f n :=
    Finset.sum_congr rfl (fun n hn => (Set.indicator_of_mem (hsub n hn) _).symm)
  have hprod : ∏ p ∈ s with p.Prime, ∑' n : ℕ, f (p ^ n) =
      ∏ p ∈ s, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    rw [Finset.filter_true_of_mem (fun p hp => Nat.prime_of_mem_primeFactors (hs ▸ hp))]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp := Nat.prime_of_mem_primeFactors (hs ▸ hp)
    simp_rw [hpow hp]
    exact tsum_geometric_of_lt_one (hnn p) (hlt hp)
  show ∑ n ∈ smoothDivisors a M, f n ≤ _
  rw [heq, ← hprod]
  exact hle

theorem euler_prod_le {σ η : ℝ} (hσ : 0 < σ) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℤ, a ≠ 0 →
      ∏ p ∈ a.natAbs.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ C * (|(a : ℝ)|) ^ η := by
  -- `c` bounds every factor; factors with `p^σ ≥ 2` and `p^η ≥ 2` are `≤ p^η`.
  set c : ℝ := (1 - (2 : ℝ) ^ (-σ))⁻¹
  have h2 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hc1 : 1 ≤ c := by
    have : 0 < (2 : ℝ) ^ (-σ) := by positivity
    rw [show c = (1 - (2 : ℝ) ^ (-σ))⁻¹ from rfl]
    exact one_le_inv₀ (by linarith) |>.mpr (by linarith)
  obtain ⟨P, hP⟩ : ∃ P : ℕ, ∀ p : ℕ, P ≤ p → 2 ≤ (p : ℝ) ^ σ ∧ 2 ≤ (p : ℝ) ^ η := by
    have t1 := (tendsto_rpow_atTop hσ).comp tendsto_natCast_atTop_atTop
    have t2 := (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
    obtain ⟨P, hP⟩ := Filter.eventually_atTop.mp
      ((t1.eventually_ge_atTop 2).and (t2.eventually_ge_atTop 2))
    exact ⟨P, fun p hp => hP p hp⟩
  refine ⟨c ^ P, by positivity, fun a ha => ?_⟩
  have hfac : ∀ p ∈ a.natAbs.primeFactors, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      (if p < P then c else 1) * (p : ℝ) ^ η := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpr.one_lt
    have hp0 : (0 : ℝ) < p := by linarith
    have hlt : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith)
    have hpη : 1 ≤ (p : ℝ) ^ η := Real.one_le_rpow hp1.le hη.le
    split_ifs with hpP
    · have : (p : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hpr.two_le) (by linarith)
      calc (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ c := inv_anti₀ (by linarith) (by linarith)
        _ ≤ c * (p : ℝ) ^ η := le_mul_of_one_le_right (by linarith) hpη
    · push Not at hpP
      obtain ⟨h1, h2⟩ := hP p hpP
      have e : (p : ℝ) ^ (-σ) = ((p : ℝ) ^ σ)⁻¹ := Real.rpow_neg hp0.le σ
      have hq : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
        rw [e]; rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
      rw [one_mul]
      calc (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 2 := by
            rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        _ ≤ _ := h2
  refine (Finset.prod_le_prod (fun p hp => inv_nonneg.mpr (by
      have hpr := Nat.prime_of_mem_primeFactors hp
      have : (p : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast hpr.one_lt) (by linarith)
      linarith)) hfac).trans ?_
  rw [Finset.prod_mul_distrib]
  have hA : ∏ p ∈ a.natAbs.primeFactors, (if p < P then c else 1) ≤ c ^ P := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    refine pow_le_pow_right₀ hc1 ?_
    calc (a.natAbs.primeFactors.filter (· < P)).card ≤ (Finset.range P).card :=
          Finset.card_le_card (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
      _ = P := Finset.card_range P
  have hB : ∏ p ∈ a.natAbs.primeFactors, (p : ℝ) ^ η ≤ (|(a : ℝ)|) ^ η := by
    rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
    refine Real.rpow_le_rpow (by positivity) ?_ hη.le
    have hd := Nat.prod_primeFactors_dvd a.natAbs
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hd
    have : (((∏ p ∈ a.natAbs.primeFactors, p : ℕ)) : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast hle
    rw [Nat.cast_prod] at this
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  exact mul_le_mul hA hB (by positivity) (by positivity)

/-- **`#{n'' ≤ M : n'' ∣ a^∞} ≤ C_η (|a| M)^η`.** -/
theorem card_smoothDivisors_le {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℤ, a ≠ 0 → ∀ M : ℝ, 1 ≤ M →
      ((smoothDivisors a M).card : ℝ) ≤ C * (|(a : ℝ)| * M) ^ η := by
  obtain ⟨C, hC, hb⟩ := euler_prod_le hη hη
  refine ⟨C, hC, fun a ha M hM => ?_⟩
  have h1 : ((smoothDivisors a M).card : ℝ) ≤
      ∑ n ∈ smoothDivisors a M, M ^ η * (n : ℝ) ^ (-η) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    refine Finset.sum_le_sum (fun n hn => ?_)
    unfold smoothDivisors at hn
    have hn' := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'.1
    have hnM : (n : ℝ) ≤ M := (Nat.le_floor_iff (by linarith)).mp hn'.2
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv, one_le_div (by positivity)]
    exact Real.rpow_le_rpow hn0.le hnM hη.le
  rw [← Finset.mul_sum] at h1
  refine h1.trans ?_
  have := (sum_rpow_neg_smoothDivisors_le (a := a) hη M).trans (hb a ha)
  rw [Real.mul_rpow (abs_nonneg _) (by linarith)]
  calc M ^ η * ∑ n ∈ smoothDivisors a M, (n : ℝ) ^ (-η) ≤ M ^ η * (C * |(a : ℝ)| ^ η) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

end

end Goldbach1745928.V7.Lichtman
