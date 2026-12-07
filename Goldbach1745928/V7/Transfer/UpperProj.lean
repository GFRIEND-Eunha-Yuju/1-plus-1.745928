import Goldbach1745928.V7.Transfer.UpperGrid
import Goldbach1745928.V7.Transfer.UpperMertens

/-!
# Upper certificate (A): projection of the residual Rosser mass (V7 (P3))

With `w = N^ξ`, `ξ = m₀/n`, and `S_Z` the S1 sieve at `N^Z` (`ξ ≤ Z ≤ 1`):
the decreasing prime list of `S_Z` is `resL N ξ Z ++ (primes of flP)` (no prime has
exponent exactly `ξ`), so `Projection.cubic_projection` gives
`V(w) · admittedMass(cubicAccept D 1, ν, resL) ≤ S_Z.mainSum (upperRosserWeight P_Z D)`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.Projection MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve
open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

theorem goldbachNu_bounds (m : ℕ) :
    0 ≤ AnalyticNumberTheory.Sieve.goldbachNu m ∧ AnalyticNumberTheory.Sieve.goldbachNu m ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  unfold AnalyticNumberTheory.Sieve.goldbachNu
  rw [ArithmeticFunction.prodPrimeFactors_apply hm.ne']
  have hf : ∀ r ∈ m.primeFactors, 0 ≤ 1 / ((r : ℝ) - 1) ∧ 1 / ((r : ℝ) - 1) ≤ 1 := by
    intro r hr
    have : (2 : ℝ) ≤ r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).two_le
    exact ⟨by apply div_nonneg <;> linarith, by rw [div_le_one (by linarith)]; linarith⟩
  exact ⟨Finset.prod_nonneg fun r hr => (hf r hr).1,
    Finset.prod_le_one (fun r hr => (hf r hr).1) fun r hr => (hf r hr).2⟩

/-- No prime coprime to `N` has a rational exponent `m₀/n` (for `n > 0`). -/
theorem ex_ne_rat {N p n m₀ : ℕ} (hN : 1 < N) (hn : 0 < n) (hp : p.Prime) (hpN : ¬ p ∣ N) :
    ex N p ≠ (m₀ : ℝ) / n := by
  intro h
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold ex at h
  rw [div_eq_div_iff hl.ne' hn'.ne'] at h
  have h2 : Real.log ((p : ℝ) ^ n) = Real.log ((N : ℝ) ^ m₀) := by
    rw [Real.log_pow, Real.log_pow]; linarith
  have hp0 : (0 : ℝ) < (p : ℝ) ^ n := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    positivity
  have hN0 : (0 : ℝ) < (N : ℝ) ^ m₀ := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    positivity
  have h3 : ((p : ℝ) ^ n) = (N : ℝ) ^ m₀ := Real.log_injOn_pos hp0 hN0 h2
  have h4 : p ^ n = N ^ m₀ := by exact_mod_cast h3
  have h5 : p ∣ N ^ m₀ := h4 ▸ dvd_pow_self p hn.ne'
  exact hpN (hp.dvd_of_dvd_pow h5)

/-- The S1 product as a full mass. -/
theorem fullMass_flP (N : ℕ) (hEven : Even N) (ξ : ℝ) :
    fullMass AnalyticNumberTheory.Sieve.goldbachNu ((flP N ξ).primeFactors.sort (· ≥ ·)) =
      AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
        (goldbachS1BoundingSieve N hEven 0 ((N : ℝ) ^ ξ)) := by
  unfold fullMass AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  rfl

theorem ex_lt_iff_lt_rpow {N p : ℕ} (hN : 1 < N) (hp : 1 ≤ p) {Z : ℝ} :
    ex N p < Z ↔ (p : ℝ) < (N : ℝ) ^ Z := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos hN1
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  unfold ex
  rw [div_lt_iff₀ hl, ← Real.log_rpow (by linarith), Real.log_lt_log_iff hp0 (by positivity)]

theorem mem_sifting_iff_lt {N p : ℕ} {z : ℝ} :
    p ∈ goldbachS1SiftingPrimes N z ↔ (p : ℝ) < z ∧ p.Prime ∧ ¬ p ∣ N := by
  rw [mem_goldbachS1SiftingPrimes_iff, Nat.lt_ceil]

/-- The decreasing S1 primes below `N^Z` split at `w = N^{m₀/n}`. -/
theorem sort_S1_eq {N n m₀ : ℕ} (hN : 1 < N) (hEven : Even N) (hn : 0 < n) {Z : ℝ}
    (hZ1 : Z ≤ 1) (hξZ : (m₀ : ℝ) / n ≤ Z) :
    (goldbachS1ProdPrimes N ((N : ℝ) ^ Z)).primeFactors.sort (· ≥ ·) =
      resL N ((m₀ : ℝ) / n) Z ++ (flP N ((m₀ : ℝ) / n)).primeFactors.sort (· ≥ ·) := by
  set ξ := (m₀ : ℝ) / n
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  set L₂ := (flP N ξ).primeFactors.sort (· ≥ ·)
  have hmem2 : ∀ p, p ∈ L₂ ↔ (p : ℝ) < (N : ℝ) ^ ξ ∧ p.Prime ∧ ¬ p ∣ N := by
    intro p
    rw [Finset.mem_sort, flP, goldbachS1ProdPrimes_primeFactors, mem_sifting_iff_lt]
  have hpw : (resL N ξ Z ++ L₂).Pairwise (· > ·) := by
    refine List.pairwise_append.mpr ⟨resL_pairwise N ξ Z, (Finset.sortedGT_sort _).pairwise,
      fun a ha b hb => ?_⟩
    obtain ⟨hal, haξ, -⟩ := mem_resL.mp ha
    obtain ⟨hb1, hbp, -⟩ := (hmem2 b).mp hb
    have ha1 : 1 ≤ a := (prime_of_allowed hal).one_lt.le
    have : (N : ℝ) ^ ξ < a := by
      by_contra hc; push Not at hc
      have := (ex_lt_iff_lt_rpow hN ha1 (Z := ξ)).mpr
      rcases eq_or_lt_of_le hc with he | hlt
      · -- `a = N^ξ` forces `ex N a = ξ`
        have hξe : ex N a = ξ := by
          unfold ex; rw [he, Real.log_rpow (by linarith)]
          field_simp [(Real.log_pos hN1).ne']
        exact ex_ne_rat hN hn (prime_of_allowed hal) (Finset.mem_filter.mp hal).2.2.2 hξe
      · linarith [this hlt]
    have : (b : ℝ) < a := by linarith
    exact_mod_cast this
  refine ((List.toFinset_sort (· ≥ ·) (hpw.imp fun h => h.ne')).mpr (hpw.imp fun h => h.le)) ▸ ?_
  congr 1
  ext p
  rw [goldbachS1ProdPrimes_primeFactors, mem_sifting_iff_lt, List.mem_toFinset, List.mem_append,
    hmem2, mem_resL]
  constructor
  · rintro ⟨hpz, hp, hpN⟩
    have hp1 : 1 ≤ p := hp.one_lt.le
    by_cases hlt : (p : ℝ) < (N : ℝ) ^ ξ
    · exact Or.inr ⟨hlt, hp, hpN⟩
    · left
      push Not at hlt
      have hp2 : 2 < p := by
        rcases hp.eq_two_or_odd' with h2 | hodd
        · exact absurd (h2 ▸ even_iff_two_dvd.mp hEven) hpN
        · have := hp.two_le
          rcases Nat.lt_or_ge 2 p with h | h
          · exact h
          · have : p = 2 := by omega
            subst this; exact absurd (even_iff_two_dvd.mp hEven) hpN
      have hpN' : p ≤ N := by
        have : (p : ℝ) ≤ N := by
          have := hpz.le.trans (Real.rpow_le_rpow_of_exponent_le hN1.le hZ1)
          rwa [Real.rpow_one] at this
        exact_mod_cast this
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hp2, hpN⟩, ?_,
        (ex_lt_iff_lt_rpow hN hp1).mpr hpz⟩
      rcases eq_or_lt_of_le hlt with he | hgt
      · exfalso
        have hξe : ex N p = ξ := by
          unfold ex; rw [← he, Real.log_rpow (by linarith)]
          field_simp [(Real.log_pos hN1).ne']
        exact ex_ne_rat hN hn hp hpN hξe
      · by_contra hc; push Not at hc
        rcases eq_or_lt_of_le hc with he | hlt'
        · exact ex_ne_rat hN hn hp hpN he
        · linarith [(ex_lt_iff_lt_rpow hN hp1).mp hlt']
  · rintro (⟨hal, hξp, hpZ⟩ | ⟨hlt, hp, hpN⟩)
    · obtain ⟨-, hp, -, hpN⟩ := Finset.mem_filter.mp hal
      exact ⟨(ex_lt_iff_lt_rpow hN hp.one_lt.le).mp hpZ, hp, hpN⟩
    · exact ⟨hlt.trans_le (Real.rpow_le_rpow_of_exponent_le hN1.le hξZ), hp, hpN⟩

/-- **Projection (P3)**: `V(w) · M_w^+ ≤` the full upper Rosser main sum. -/
theorem proj_upper {N n m₀ : ℕ} (hN : 1 < N) (hEven : Even N) (hn : 0 < n) {Z : ℝ}
    (hZ1 : Z ≤ 1) (hξZ : (m₀ : ℝ) / n ≤ Z) {D : ℕ} (hD : 1 < D) :
    AnalyticNumberTheory.Sieve.sieveProductPrimeFactors
        (goldbachS1BoundingSieve N hEven 0 ((N : ℝ) ^ ((m₀ : ℝ) / n))) *
      admittedMass (cubicAccept (D : ℝ) 1) AnalyticNumberTheory.Sieve.goldbachNu []
        (resL N ((m₀ : ℝ) / n) Z) ≤
    (goldbachS1BoundingSieve N hEven 0 ((N : ℝ) ^ Z)).mainSum
      (upperRosserWeight (goldbachS1BoundingSieve N hEven 0 ((N : ℝ) ^ Z)).prodPrimes D) := by
  rw [mainSum_upperRosserWeight_eq_admittedMass _ hD]
  have h := (cubic_projection (D : ℝ) goldbachNu_bounds (resL N ((m₀ : ℝ) / n) Z)
    ((flP N ((m₀ : ℝ) / n)).primeFactors.sort (· ≥ ·))).1
  rw [fullMass_flP N hEven] at h
  have e : (goldbachS1BoundingSieve N hEven 0 ((N : ℝ) ^ Z)).prodPrimes.primeFactors.sort (· ≥ ·) =
      resL N ((m₀ : ℝ) / n) Z ++ (flP N ((m₀ : ℝ) / n)).primeFactors.sort (· ≥ ·) :=
    sort_S1_eq hN hEven hn hZ1 hξZ
  rw [e]
  exact h

end Goldbach1745928.V7.Transfer
