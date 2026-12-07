import Goldbach1745928.V7.Weight.TransferDraft
import Goldbach1745928.V7.Weight.Walls
import Goldbach1745928.V7.Weight.CertS4
import Goldbach1745928.V7.Weight.CertS5
import Goldbach1745928.V7.Weight.CertS6
import Goldbach1745928.V7.Weight.CertS7
import Goldbach1745928.V7.Weight.CertS10
import Goldbach1745928.V7.Weight.CertSBB

/-!
# The eleven marked counts of V7 (W) as marked-transfer instances

For each `Sⱼ` we record
* the marked-count identity `sieveNormalizedMark i = markedNormalized r D z` (exact, finite),
* the cap used in V7 §5 and its `MarkedData`,
* the directed bound obtained from `MarkedTransferDraft` (plus Buchstab expansion for
  `S₁, S₂, S₃, S₈, S₉`),
* the numerical certificate comparing the density integral with the transcript endpoint.
-/

namespace Goldbach1745928.V7.Weight

open Finset MeasureTheory Filter
open scoped Classical

/-! ## Domains -/

/-- The unmarked root: the single point of `Fin 0 → ℝ`. -/
def rootDomain : Set (Fin 0 → ℝ) := Set.univ

/-- One mark with exponent in `[a, b)`. -/
def singleDomain (a b : ℝ) : Set (Fin 1 → ℝ) := {t | a ≤ t 0 ∧ t 0 < b}

/-- Two marks `t₀ ∈ [a,b)`, `t₁ ∈ [c,d)`, `t₁ < t₀`. -/
def pairDomain (a b c d : ℝ) : Set (Fin 2 → ℝ) :=
  {t | a ≤ t 0 ∧ t 0 < b ∧ c ≤ t 1 ∧ t 1 < d ∧ t 1 < t 0}

/-- Constant cutoff exponent. -/
def constCut {r : ℕ} (c : ℝ) : (Fin r → ℝ) → ℝ := fun _ => c

/-! ## Exact marked-count identities -/

theorem markTuples_root (N : ℕ) : markTuples N 0 rootDomain = {fun i => i.elim0} := by
  ext ℓ
  simp only [markTuples, mem_filter, Fintype.mem_piFinset, mem_singleton]
  constructor
  · intro _
    funext i
    exact i.elim0
  · intro _
    exact ⟨fun i => i.elim0, fun i => i.elim0, Set.mem_univ _⟩

/-- Unmarked root counts: `S(𝒜, N^c)` over the prime inputs. -/
theorem markedNormalized_root (N : ℕ) (c : ℝ) :
    markedNormalized 0 rootDomain (constCut c) N =
      (∑ p ∈ range N, if p ∈ primeInputs N ∧
        Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ c) (N - p) then (1 : ℝ) else 0) / H N := by
  unfold markedNormalized markedCount
  congr 1
  rw [Nat.cast_sum, primeInputs, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [markTuples_root, Finset.filter_singleton]
  have hmem : p ∈ (range N).filter (fun p => p.Prime ∧ ¬ p ∣ N) ↔ p.Prime ∧ ¬ p ∣ N := by
    simp [hp]
  by_cases hpP : p.Prime ∧ ¬ p ∣ N
  · by_cases hs : Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ c) (N - p)
    · simp [hpP, hs, constCut, hmem]
    · simp [hpP, hs, constCut, hmem]
  · simp [hpP, hmem]

theorem sieveNormalizedMark_s1 (N : ℕ) :
    sieveNormalizedMark 0 N = markedNormalized 0 rootDomain (constCut (9 / 100)) N := by
  rw [markedNormalized_root, sieveNormalizedMark]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold sieveMarksAt
  split_ifs <;> rfl

theorem sieveNormalizedMark_s2 (N : ℕ) :
    sieveNormalizedMark 1 N = markedNormalized 0 rootDomain (constCut (31 / 200)) N := by
  rw [markedNormalized_root, sieveNormalizedMark]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp at hp
  have hx : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hle : (N : ℝ) ^ (9 / 100 : ℝ) ≤ (N : ℝ) ^ (31 / 200 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  unfold sieveMarksAt
  by_cases hin : p ∈ primeInputs N
  · by_cases hβ : Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ (31 / 200 : ℝ)) (N - p)
    · have hα := Buchstab.survives_of_le hle hβ
      simp [hin, hβ, hα, remainderMarks, MarkedCounts.component]
    · by_cases hα : Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ (9 / 100 : ℝ)) (N - p)
      · simp [hin, hβ, hα, remainderMarks, MarkedCounts.component]
      · simp [hin, hβ, hα, MarkedCounts.zero, MarkedCounts.component]
  · simp [hin, MarkedCounts.zero, MarkedCounts.component]

theorem rpow_le_natCast_iff {N q : ℕ} (hN : 2 ≤ N) (hq : 0 < q) (a : ℝ) :
    (N : ℝ) ^ a ≤ q ↔ a ≤ Real.log q / Real.log N := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos hN'
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [le_div_iff₀ hl, ← Real.log_rpow (by linarith), Real.log_le_log_iff (by positivity) hq']

theorem natCast_lt_rpow_iff {N q : ℕ} (hN : 2 ≤ N) (hq : 0 < q) (b : ℝ) :
    (q : ℝ) < (N : ℝ) ^ b ↔ Real.log q / Real.log N < b := by
  have hN' : (1 : ℝ) < N := by exact_mod_cast hN
  have hl : 0 < Real.log N := Real.log_pos hN'
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [div_lt_iff₀ hl, ← Real.log_rpow (by linarith), Real.log_lt_log_iff hq' (by positivity)]

/-- Interval marks of `N - p` are exactly the one-mark tuples dividing `N - p`. -/
theorem card_intervalMarks_eq {N p : ℕ} (hN : 2 ≤ N) (he : Even N) (hp : p ∈ primeInputs N)
    (a b : ℝ) :
    (intervalMarks N (N - p) a b).card =
      ((markTuples N 1 (singleDomain a b)).filter fun ℓ => (∏ i, ℓ i) ∣ N - p).card := by
  have hpN : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  have hm : N - p ≠ 0 := by omega
  symm
  refine Finset.card_nbij' (fun ℓ => ℓ 0) (fun q => fun _ => q) ?_ ?_ ?_ ?_
  · intro ℓ hℓ
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, markTuples, Finset.mem_filter,
      Fintype.mem_piFinset, Fin.prod_univ_one] at hℓ
    obtain ⟨⟨hall, _, hD⟩, hdvd⟩ := hℓ
    have hprime : (ℓ 0).Prime := (Finset.mem_filter.mp (hall 0)).2.1
    have hD' : a ≤ Real.log (ℓ 0) / Real.log N ∧ Real.log (ℓ 0) / Real.log N < b := hD
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, intervalMarks,
      Nat.mem_primeFactors]
    exact ⟨⟨hprime, hdvd, hm⟩, (rpow_le_natCast_iff hN hprime.pos a).mpr hD'.1,
      (natCast_lt_rpow_iff hN hprime.pos b).mpr hD'.2⟩
  · intro q hq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, intervalMarks,
      Nat.mem_primeFactors] at hq
    obtain ⟨⟨hprime, hdvd, _⟩, hlo, hhi⟩ := hq
    have hlist : q ∈ (N - p).primeFactorsList :=
      (Nat.mem_primeFactorsList hm).mpr ⟨hprime, hdvd⟩
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, markTuples, Finset.mem_filter,
      Fintype.mem_piFinset, Fin.prod_univ_one]
    refine ⟨⟨fun _ => factor_mem_allowedPrimes he hp hlist, ?_, ?_⟩, hdvd⟩
    · intro i j hij
      exfalso
      have hi := i.isLt
      have hj := j.isLt
      have : i.val < j.val := hij
      omega
    · exact ⟨(rpow_le_natCast_iff hN hprime.pos a).mp hlo,
        (natCast_lt_rpow_iff hN hprime.pos b).mp hhi⟩
  · intro ℓ _
    funext i
    rw [Subsingleton.elim i 0]
  · intro q _
    rfl

/-- Single-mark counts: component `i` is the interval `[a,b)` of `remainderMarks`. -/
theorem sieveNormalizedMark_single {N : ℕ} (hN : 2 ≤ N) (he : Even N) (i : Fin 11) (a b : ℝ)
    (_ha : 9 / 100 ≤ a)
    (hi : ∀ m, (remainderMarks N m).component i = (intervalMarks N m a b).card) :
    sieveNormalizedMark i N = markedNormalized 1 (singleDomain a b) (constCut (9 / 100)) N := by
  unfold sieveNormalizedMark markedNormalized markedCount
  congr 1
  rw [Nat.cast_sum, primeInputs, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hpP : p.Prime ∧ ¬ p ∣ N
  · have hin : p ∈ primeInputs N := Finset.mem_filter.mpr ⟨hp, hpP⟩
    rw [if_pos hpP]
    unfold sieveMarksAt
    by_cases hs : Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ (9 / 100 : ℝ)) (N - p)
    · rw [if_pos ⟨hin, hs⟩, hi, card_intervalMarks_eq hN he hin]
      have hf : (markTuples N 1 (singleDomain a b)).filter (fun ℓ => (∏ i, ℓ i) ∣ N - p) =
          (markTuples N 1 (singleDomain a b)).filter (fun ℓ => (∏ i, ℓ i) ∣ N - p ∧
            Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ constCut (9 / 100) (expo N ℓ))
              (N - p)) :=
        Finset.filter_congr fun ℓ _ => by simp [constCut, hs]
      rw [hf]
    · rw [if_neg (fun h => hs h.2)]
      simp [constCut, hs]
  · have hin : p ∉ primeInputs N := fun h => hpP (Finset.mem_filter.mp h).2
    rw [if_neg hpP]
    simp [sieveMarksAt, hin]

/-- Generic form: a component whose per-remainder value is the number of mark tuples in
`D` dividing `N - p` equals the marked count at cutoff `α`. -/
theorem sieveNormalizedMark_eq_marked {N : ℕ} (i : Fin 11) {r : ℕ} (D : Set (Fin r → ℝ))
    (hcard : ∀ p ∈ primeInputs N, (remainderMarks N (N - p)).component i =
      (((markTuples N r D).filter fun ℓ => (∏ i, ℓ i) ∣ N - p).card : ℝ)) :
    sieveNormalizedMark i N = markedNormalized r D (constCut (9 / 100)) N := by
  unfold sieveNormalizedMark markedNormalized markedCount
  congr 1
  rw [Nat.cast_sum, primeInputs, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p hp => ?_
  by_cases hpP : p.Prime ∧ ¬ p ∣ N
  · have hin : p ∈ primeInputs N := Finset.mem_filter.mpr ⟨hp, hpP⟩
    rw [if_pos hpP]
    unfold sieveMarksAt
    by_cases hs : Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ (9 / 100 : ℝ)) (N - p)
    · rw [if_pos ⟨hin, hs⟩, hcard p hin]
      have hf : (markTuples N r D).filter (fun ℓ => (∏ i, ℓ i) ∣ N - p) =
          (markTuples N r D).filter (fun ℓ => (∏ i, ℓ i) ∣ N - p ∧
            Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ constCut (9 / 100) (expo N ℓ))
              (N - p)) :=
        Finset.filter_congr fun ℓ _ => by simp [constCut, hs]
      rw [hf]
    · rw [if_neg (fun h => hs h.2)]
      simp [constCut, hs]
  · have hin : p ∉ primeInputs N := fun h => hpP (Finset.mem_filter.mp h).2
    rw [if_neg hpP]
    simp [sieveMarksAt, hin]

/-- Pair marks from two disjoint ordered intervals `[c,d) < [a,b)`. -/
theorem card_pairProduct_eq {N p : ℕ} (hN : 2 ≤ N) (he : Even N) (hp : p ∈ primeInputs N)
    (a b c d : ℝ) (hdb : d ≤ a) :
    (intervalMarks N (N - p) a b ×ˢ intervalMarks N (N - p) c d).card =
      ((markTuples N 2 (pairDomain a b c d)).filter fun ℓ => (∏ i, ℓ i) ∣ N - p).card := by
  have hpN : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  have hm : N - p ≠ 0 := by omega
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  symm
  refine Finset.card_nbij' (fun ℓ => (ℓ 0, ℓ 1)) (fun x => ![x.1, x.2]) ?_ ?_ ?_ ?_
  · intro ℓ hℓ
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, markTuples, Finset.mem_filter,
      Fintype.mem_piFinset, Fin.prod_univ_two] at hℓ
    obtain ⟨⟨hall, _, hD⟩, hdvd⟩ := hℓ
    have h0 : (ℓ 0).Prime := (Finset.mem_filter.mp (hall 0)).2.1
    have h1 : (ℓ 1).Prime := (Finset.mem_filter.mp (hall 1)).2.1
    obtain ⟨ha', hb', hc', hd', -⟩ := hD
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, intervalMarks,
      Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨⟨h0, dvd_trans (dvd_mul_right _ _) hdvd, hm⟩,
        (rpow_le_natCast_iff hN h0.pos a).mpr ha', (natCast_lt_rpow_iff hN h0.pos b).mpr hb'⟩,
      ⟨⟨h1, dvd_trans (dvd_mul_left _ _) hdvd, hm⟩,
        (rpow_le_natCast_iff hN h1.pos c).mpr hc', (natCast_lt_rpow_iff hN h1.pos d).mpr hd'⟩⟩
  · intro x hx
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, intervalMarks,
      Finset.mem_filter, Nat.mem_primeFactors] at hx
    obtain ⟨⟨⟨hx0, hdx, _⟩, hxa, hxb⟩, ⟨hy0, hdy, _⟩, hyc, hyd⟩ := hx
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hyx : (x.2 : ℝ) < x.1 :=
      hyd.trans_le ((Real.rpow_le_rpow_of_exponent_le hN1 hdb).trans hxa)
    have hyx' : x.2 < x.1 := by exact_mod_cast hyx
    have hcop : Nat.Coprime x.1 x.2 := (Nat.coprime_primes hx0 hy0).mpr hyx'.ne'
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, markTuples, Finset.mem_filter,
      Fintype.mem_piFinset, Fin.prod_univ_two]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · exact factor_mem_allowedPrimes he hp ((Nat.mem_primeFactorsList hm).mpr ⟨hx0, hdx⟩)
      · exact factor_mem_allowedPrimes he hp ((Nat.mem_primeFactorsList hm).mpr ⟨hy0, hdy⟩)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · have hlt : Real.log (x.2 : ℝ) / Real.log N < Real.log (x.1 : ℝ) / Real.log N :=
        div_lt_div_of_pos_right (Real.log_lt_log (by exact_mod_cast hy0.pos) hyx) hl
      exact ⟨(rpow_le_natCast_iff hN hx0.pos a).mp hxa, (natCast_lt_rpow_iff hN hx0.pos b).mp hxb,
        (rpow_le_natCast_iff hN hy0.pos c).mp hyc, (natCast_lt_rpow_iff hN hy0.pos d).mp hyd, hlt⟩
    · simpa using hcop.mul_dvd_of_dvd_of_dvd hdx hdy
  · intro ℓ _
    funext i
    fin_cases i <;> rfl
  · intro x _
    rfl

/-- Unordered pairs inside one interval `[a,b)`. -/
theorem card_pairSame_eq {N p : ℕ} (hN : 2 ≤ N) (he : Even N) (hp : p ∈ primeInputs N)
    (a b : ℝ) :
    ((intervalMarks N (N - p) a b).powersetCard 2).card =
      ((markTuples N 2 (pairDomain a b a b)).filter fun ℓ => (∏ i, ℓ i) ∣ N - p).card := by
  have hpN : p < N := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  have hm : N - p ≠ 0 := by omega
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hmk : ∀ x y : ℕ, y < x → x ∈ intervalMarks N (N - p) a b →
      y ∈ intervalMarks N (N - p) a b →
      (![x, y] : Fin 2 → ℕ) ∈ (markTuples N 2 (pairDomain a b a b)).filter
        (fun ℓ => (∏ i, ℓ i) ∣ N - p) := by
    intro x y hyx hx hy
    simp only [intervalMarks, Finset.mem_filter, Nat.mem_primeFactors] at hx hy
    obtain ⟨⟨hx0, hdx, _⟩, hxa, hxb⟩ := hx
    obtain ⟨⟨hy0, hdy, _⟩, hya, hyb⟩ := hy
    have hcop : Nat.Coprime x y := (Nat.coprime_primes hx0 hy0).mpr hyx.ne'
    simp only [markTuples, Finset.mem_filter, Fintype.mem_piFinset, Fin.prod_univ_two]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · exact factor_mem_allowedPrimes he hp ((Nat.mem_primeFactorsList hm).mpr ⟨hx0, hdx⟩)
      · exact factor_mem_allowedPrimes he hp ((Nat.mem_primeFactorsList hm).mpr ⟨hy0, hdy⟩)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · have hyx' : (y : ℝ) < x := by exact_mod_cast hyx
      have hlt : Real.log (y : ℝ) / Real.log N < Real.log (x : ℝ) / Real.log N :=
        div_lt_div_of_pos_right (Real.log_lt_log (by exact_mod_cast hy0.pos) hyx') hl
      exact ⟨(rpow_le_natCast_iff hN hx0.pos a).mp hxa, (natCast_lt_rpow_iff hN hx0.pos b).mp hxb,
        (rpow_le_natCast_iff hN hy0.pos a).mp hya, (natCast_lt_rpow_iff hN hy0.pos b).mp hyb, hlt⟩
    · simpa using hcop.mul_dvd_of_dvd_of_dvd hdx hdy
  have hmax : ∀ (u : Fin 2 → ℕ), u 1 < u 0 → ∀ hne : ({u 0, u 1} : Finset ℕ).Nonempty,
      ({u 0, u 1} : Finset ℕ).max' hne = u 0 ∧ ({u 0, u 1} : Finset ℕ).min' hne = u 1 := by
    intro u hu hne
    constructor
    · apply le_antisymm
      · apply Finset.max'_le
        intro q hq
        rw [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> omega
      · exact Finset.le_max' _ _ (by simp)
    · apply le_antisymm
      · exact Finset.min'_le _ _ (by simp)
      · apply Finset.le_min'
        intro q hq
        rw [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> omega
  symm
  refine Finset.card_bij (fun ℓ _ => ({ℓ 0, ℓ 1} : Finset ℕ)) ?_ ?_ ?_
  · intro ℓ hℓ
    simp only [markTuples, Finset.mem_filter, Fintype.mem_piFinset, Fin.prod_univ_two] at hℓ
    obtain ⟨⟨hall, hanti, hD⟩, hdvd⟩ := hℓ
    have h0 : (ℓ 0).Prime := (Finset.mem_filter.mp (hall 0)).2.1
    have h1 : (ℓ 1).Prime := (Finset.mem_filter.mp (hall 1)).2.1
    have h10 : ℓ 1 < ℓ 0 := hanti (show (0 : Fin 2) < 1 by decide)
    obtain ⟨ha', hb', hc', hd', -⟩ := hD
    rw [Finset.mem_powersetCard]
    refine ⟨?_, Finset.card_pair h10.ne'⟩
    intro q hq
    rw [Finset.mem_insert, Finset.mem_singleton] at hq
    simp only [intervalMarks, Finset.mem_filter, Nat.mem_primeFactors]
    rcases hq with rfl | rfl
    · exact ⟨⟨h0, dvd_trans (dvd_mul_right _ _) hdvd, hm⟩,
        (rpow_le_natCast_iff hN h0.pos a).mpr ha', (natCast_lt_rpow_iff hN h0.pos b).mpr hb'⟩
    · exact ⟨⟨h1, dvd_trans (dvd_mul_left _ _) hdvd, hm⟩,
        (rpow_le_natCast_iff hN h1.pos a).mpr hc', (natCast_lt_rpow_iff hN h1.pos b).mpr hd'⟩
  · intro ℓ hℓ ℓ' hℓ' heq
    simp only [markTuples, Finset.mem_filter] at hℓ hℓ'
    have h10 : ℓ 1 < ℓ 0 := hℓ.1.2.1 (show (0 : Fin 2) < 1 by decide)
    have h10' : ℓ' 1 < ℓ' 0 := hℓ'.1.2.1 (show (0 : Fin 2) < 1 by decide)
    have hne : ({ℓ 0, ℓ 1} : Finset ℕ).Nonempty := by simp
    have e1 := hmax ℓ h10 hne
    have e2 := hmax ℓ' h10' (heq ▸ hne)
    simp only [heq] at e1
    funext i
    fin_cases i
    · exact e1.1.symm.trans e2.1
    · exact e1.2.symm.trans e2.2
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨hsub, hcard⟩ := hs
    obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
    have hx : x ∈ intervalMarks N (N - p) a b := hsub (by simp)
    have hy : y ∈ intervalMarks N (N - p) a b := hsub (by simp)
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨![y, x], hmk y x h hy hx, by simp [Finset.pair_comm]⟩
    · exact ⟨![x, y], hmk x y h hx hy, by simp⟩

theorem sieveNormalizedMark_pairProduct {N : ℕ} (hN : 2 ≤ N) (he : Even N) (i : Fin 11)
    (a b c d : ℝ) (_hc : 9 / 100 ≤ c) (hdb : d ≤ a)
    (hi : ∀ m, (remainderMarks N m).component i =
      (intervalMarks N m a b ×ˢ intervalMarks N m c d).card) :
    sieveNormalizedMark i N = markedNormalized 2 (pairDomain a b c d) (constCut (9 / 100)) N :=
  sieveNormalizedMark_eq_marked i _ fun p hp => by
    rw [hi, card_pairProduct_eq hN he hp a b c d hdb]

theorem sieveNormalizedMark_pairSame {N : ℕ} (hN : 2 ≤ N) (he : Even N) (i : Fin 11)
    (a b : ℝ) (_ha : 9 / 100 ≤ a)
    (hi : ∀ m, (remainderMarks N m).component i =
      ((intervalMarks N m a b).powersetCard 2).card) :
    sieveNormalizedMark i N = markedNormalized 2 (pairDomain a b a b) (constCut (9 / 100)) N :=
  sieveNormalizedMark_eq_marked i _ fun p hp => by
    rw [hi, card_pairSame_eq hN he hp a b]

/-! ## Caps of V7 §5 -/

/-- Single marks: `T(u) = max(v(u), 1/2)` if this exceeds `2u`, otherwise `1/2`. -/
noncomputable def singleCap (u : ℝ) : ℝ :=
  if 2 * u < max (capV1 u) (1 / 2) then max (capV1 u) (1 / 2) else 1 / 2

/-- Double marks (`t₀ ≥ t₁` in Lean indexing). For `t₀ ≤ d₀`:
`max(v(t₀), v(t₁), v(t₀+t₁), w(t₀,t₁,α), w(t₀,α,t₁), 1/2)`; else `max(v(t₀), 1/2)`. -/
noncomputable def pairCapRaw (t : Fin 2 → ℝ) : ℝ :=
  if t 0 ≤ 25 / 128 then
    max (max (max (capV1 (t 0)) (capV1 (t 1))) (max (capV1 (t 0 + t 1)) (capW (t 0) (t 1) (9 / 100))))
      (max (capW (t 0) (9 / 100) (t 1)) (1 / 2))
  else max (capV1 (t 0)) (1 / 2)

/-- The pair cap on its positive region `T > P₂ + 2α`; below-half fallback elsewhere
(there the paper's lower integrand vanishes). -/
noncomputable def pairCap (t : Fin 2 → ℝ) : ℝ :=
  if t 0 + t 1 + 2 * (9 / 100) < pairCapRaw t then pairCapRaw t else 1 / 2

/-! ## Directed bounds for the single-application terms -/

/-- Generic packaging of a direct upper application. -/
theorem upper_of_transfer_le {r : ℕ} (hT : MarkedTransferDraft) (M : MarkedData r)
    {f : ℕ → ℝ} {c : ℝ} (hf : ∀ N, 2 ≤ N → Even N → f N = markedNormalized r M.D M.z N)
    (hs : ∃ c > 0, ∀ t ∈ M.D, (1 + c) * M.z t ≤ M.T t - ∑ i, t i ∧
      (1 + c) * M.z t + ∑ i, t i + c ≤ 1 / 2)
    (hc : upperDensity M.D M.z M.T ≤ c) :
    AsymptoticUpper f c := by
  intro ε hε
  obtain ⟨n, hn⟩ := (hT r M).2 (upperDraftHyp_of_bv hs) ε hε
  refine ⟨max n 2, fun N hN he => ?_⟩
  show f N ≤ c + ε
  rw [hf N (le_of_max_le_right hN) he]
  linarith [hn N (le_of_max_le_left hN) he]

/-- Generic packaging of a direct lower application. -/
theorem lower_of_transfer_ge {r : ℕ} (hT : MarkedTransferDraft) (M : MarkedData r)
    {f : ℕ → ℝ} {c : ℝ} (hf : ∀ N, 2 ≤ N → Even N → f N = markedNormalized r M.D M.z N)
    (hc : c ≤ lowerDensity M.D M.z M.T) :
    AsymptoticLower f c := by
  intro ε hε
  obtain ⟨n, hn⟩ := (hT r M).1 ε hε
  refine ⟨max n 2, fun N hN he => ?_⟩
  show c - ε ≤ f N
  rw [hf N (le_of_max_le_right hN) he]
  linarith [hn N (le_of_max_le_left hN) he]

/-! ## Regularity and legality of the §5 data -/

theorem measurableSet_singleDomain (a b : ℝ) : MeasurableSet (singleDomain a b) := by
  show MeasurableSet ({t : Fin 1 → ℝ | a ≤ t 0} ∩ {t | t 0 < b})
  exact (measurableSet_le measurable_const (measurable_pi_apply 0)).inter
    (measurableSet_lt (measurable_pi_apply 0) measurable_const)

theorem continuous_capV1 : Continuous capV1 := by
  unfold capV1
  fun_prop

theorem null_of_affine2 {S : Set (Fin 2 → ℝ)} (a0 a1 c : ℝ) (ha : a0 ≠ 0 ∨ a1 ≠ 0)
    (hS : ∀ t ∈ S, a0 * t 0 + a1 * t 1 + c = 0) : volume S = 0 :=
  measure_mono_null (fun t ht => hS t ht) (volume_affine2_eq_zero a0 a1 c ha)

theorem frontier_inter_subset' {X : Type*} [TopologicalSpace X] (s t : Set X) :
    frontier (s ∩ t) ⊆ frontier s ∪ frontier t :=
  (frontier_inter_subset s t).trans (Set.union_subset_union Set.inter_subset_left
    Set.inter_subset_right)

theorem frontier_singleDomain_null (a b : ℝ) : volume (frontier (singleDomain a b)) = 0 := by
  have hc : Continuous fun t : Fin 1 → ℝ => t 0 := continuous_apply 0
  have hsub : frontier (singleDomain a b) ⊆ {t : Fin 1 → ℝ | t 0 = a} ∪ {t | t 0 = b} := by
    have h1 : singleDomain a b = (fun t : Fin 1 → ℝ => t 0) ⁻¹' Set.Ico a b := rfl
    rw [h1]
    refine (hc.frontier_preimage_subset _).trans ?_
    intro t ht
    have hI : frontier (Set.Ico a b) ⊆ {a, b} := by
      rcases lt_or_ge a b with hab | hab
      · rw [frontier_Ico hab]
      · rw [Set.Ico_eq_empty (not_lt.mpr hab), frontier_empty]; exact Set.empty_subset _
    have := hI ht
    simpa [Set.mem_insert_iff] using this
  exact measure_mono_null hsub
    (measure_union_null (volume_coord1_eq_zero a) (volume_coord1_eq_zero b))

theorem singleCap_walls (a b : ℝ) : ∃ W : Set (Fin 1 → ℝ), IsClosed W ∧ volume W = 0 ∧
    ContinuousOn (fun t : Fin 1 → ℝ => singleCap (t 0)) (closure (singleDomain a b) \ W) := by
  have hc : Continuous fun t : Fin 1 → ℝ => t 0 := continuous_apply 0
  refine ⟨{t | t 0 = 1 / 3} ∪ {t | t 0 = 2 / 7} ∪ {t | t 0 = 57 / 224} ∪ {t | t 0 = 1 / 4},
    ?_, ?_, ?_⟩
  · exact (((isClosed_eq hc continuous_const).union (isClosed_eq hc continuous_const)).union
      (isClosed_eq hc continuous_const)).union (isClosed_eq hc continuous_const)
  · exact measure_union_null (measure_union_null (measure_union_null
      (volume_coord1_eq_zero _) (volume_coord1_eq_zero _)) (volume_coord1_eq_zero _))
      (volume_coord1_eq_zero _)
  · intro x hx
    obtain ⟨-, hW⟩ := hx
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hW
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hW
    apply ContinuousAt.continuousWithinAt
    have hv : ContinuousAt (fun u : ℝ => max (capV1 u) (1 / 2)) (x 0) :=
      (continuous_capV1.max continuous_const).continuousAt
    have hs : ContinuousAt singleCap (x 0) := by
      unfold singleCap
      refine continuousAt_ite_lt (continuous_const.mul continuous_id).continuousAt hv hv
        continuousAt_const ?_
      unfold capV1
      refine ne_max_of_ne (ne_min_of_ne (ne_min_of_ne ?_ ?_) ?_) ?_ <;>
        · intro h
          first
            | exact h1 (by linarith)
            | exact h2 (by linarith)
            | exact h3 (by linarith)
            | exact h4 (by linarith)
    exact ContinuousAt.comp (f := fun t : Fin 1 → ℝ => t 0) hs hc.continuousAt

theorem measurable_singleCap : Measurable fun t : Fin 1 → ℝ => singleCap (t 0) := by
  have hc : Measurable fun u : ℝ => max (capV1 u) (1 / 2) :=
    (continuous_capV1.max continuous_const).measurable
  have hs : Measurable singleCap := by
    show Measurable fun u : ℝ =>
      if 2 * u < max (capV1 u) (1 / 2) then max (capV1 u) (1 / 2) else 1 / 2
    exact Measurable.ite (measurableSet_lt (measurable_const.mul measurable_id) hc) hc
      measurable_const
  exact hs.comp (measurable_pi_apply 0)

theorem half_le_singleCap (u : ℝ) : 1 / 2 ≤ singleCap u := by
  unfold singleCap
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- `v < 3/5` everywhere: `v ≤ (3/4)(1+u)/2 + (1/4)(57/64 - 3u/2) = 153/256`. -/
theorem capV1_lt (u : ℝ) : capV1 u < 3 / 5 := by
  unfold capV1
  have h1 := min_le_left (min ((1 + u) / 2) ((32 - 34 * u) / 39)) (57 / 64 - 3 * u / 2)
  have h2 := min_le_right (min ((1 + u) / 2) ((32 - 34 * u) / 39)) (57 / 64 - 3 * u / 2)
  have h3 := min_le_left ((1 + u) / 2) ((32 - 34 * u) / 39)
  linarith

theorem singleCap_lt (u : ℝ) : singleCap u < 3 / 5 := by
  unfold singleCap
  split_ifs
  · exact max_lt (capV1_lt u) (by norm_num)
  · norm_num

/-- The single-mark cap is legal: `1/2` by BV, `v(u) > 2u` by the one-variable rule. -/
theorem singleCap_legal (t : Fin 1 → ℝ) (_ht : 0 ≤ t 0) :
    CapLegal t (9 / 100) (singleCap (t 0)) := by
  unfold singleCap
  split_ifs with h
  · by_cases hv : capV1 (t 0) ≤ 1 / 2
    · left
      rw [max_eq_right hv]
    · push Not at hv
      rw [max_eq_left hv.le] at h ⊢
      right
      refine ⟨capV1_lt _, ?_, Or.inl ⟨univ, univ_nonempty, by simp,
        fun j hj => absurd (mem_univ j) hj⟩⟩
      intro j
      rw [Subsingleton.elim j 0]
      have he : (univ.filter fun i : Fin 1 => i < 0) = ∅ := by
        ext i
        simp
      rw [he, sum_empty, zero_add]
      exact h
  · left
    exact le_rfl

theorem singleDomain_bounded (a b : ℝ) : Bornology.IsBounded (singleDomain a b) := by
  refine (Metric.isBounded_Icc (fun _ : Fin 1 => a) (fun _ => b)).subset ?_
  intro t ht
  constructor <;> intro i <;> rw [Subsingleton.elim i 0]
  · exact ht.1
  · exact ht.2.le

/-- `MarkedData` of a single-mark term with the cap `singleCap`. -/
noncomputable def singleData (a b : ℝ) (ha : 9 / 100 ≤ a) (hb1 : b ≤ 1) : MarkedData 1 where
  D := singleDomain a b
  z := constCut (9 / 100)
  T := fun t => singleCap (t 0)
  h := 9 / 100
  h_pos := by norm_num
  measurableSet_D := measurableSet_singleDomain a b
  bounded_D := singleDomain_bounded a b
  frontier_null := frontier_singleDomain_null a b
  measurable_z := measurable_const
  continuousOn_z := continuousOn_const
  walls := singleCap_walls a b
  measurable_T := measurable_singleCap
  bounded_T := ⟨1, fun t _ => by
    have h1 := half_le_singleCap (t 0)
    have h2 := singleCap_lt (t 0)
    exact abs_le.mpr ⟨by linarith, by linarith⟩⟩
  decreasing := fun t _ i j hij => by
    exfalso
    have hi := i.isLt
    have hj := j.isLt
    have : i.val < j.val := hij
    omega
  marks_ge := fun t ht i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact ha.trans ht.1
  marks_le := fun t ht i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact (ht.2.trans_le hb1).le
  cutoff_ge := fun _ _ => le_rfl
  cutoff_le := fun t ht i => by
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact ha.trans ht.1
  legal := fun t ht => singleCap_legal t (by
    have := ha.trans ht.1
    linarith)

/-- Uniform residual margin `s ≥ 2` for the single-mark upper terms (`T ≥ 1/2`, `u < τ`). -/
theorem singleData_residual (a b : ℝ) (ha : 9 / 100 ≤ a) (hb1 : b ≤ 1) (hb : b ≤ 29 / 100) :
    ∃ c > 0, ∀ t ∈ (singleData a b ha hb1).D,
      (1 + c) * (singleData a b ha hb1).z t ≤ (singleData a b ha hb1).T t - ∑ i, t i ∧
      (1 + c) * (singleData a b ha hb1).z t + ∑ i, t i + c ≤ 1 / 2 := by
  refine ⟨1 / 100, by norm_num, fun t ht => ?_⟩
  have hc := half_le_singleCap (t 0)
  have hlt : t 0 < b := ht.2
  change (1 + 1 / 100) * (9 / 100 : ℝ) ≤ singleCap (t 0) - ∑ i, t i ∧
    (1 + 1 / 100) * (9 / 100 : ℝ) + ∑ i, t i + 1 / 100 ≤ 1 / 2
  rw [Fin.sum_univ_one]
  constructor <;> linarith

/-- Pair-cap legality on pair domains inside `[α, σ) × [α, d₀)`. -/
theorem capW_lt {x y z : ℝ} (hz : 0 ≤ z) : capW x y z < 3 / 5 := by
  unfold capW psi
  split_ifs
  · have := min_le_left (min ((66 - 34 * z) / 107) (153 / 256 - 3 * z / 8)) (1 - 2 * y)
    have := min_le_right ((66 - 34 * z) / 107) (153 / 256 - 3 * z / 8)
    linarith
  · norm_num

theorem lt_mu_of_capW_pos {x y z : ℝ} (hz : 0 < z) (h : 0 < capW x y z) : x < 25 / 128 := by
  unfold capW psi at h
  split_ifs at h with hB
  · have := min_le_left (min ((66 - 34 * z) / 107) (153 / 256 - 3 * z / 8)) (1 - 2 * y)
    have := min_le_right ((66 - 34 * z) / 107) (153 / 256 - 3 * z / 8)
    linarith
  · exact absurd h (lt_irrefl 0)

theorem three_mul_lt_capV1 {x : ℝ} (hx : x ≤ 25 / 128) : 3 * x < capV1 x := by
  unfold capV1
  refine lt_min (lt_min ?_ ?_) ?_ <;> linarith

theorem two_mul_add_lt_capV1 {x y : ℝ} (hy : 0 ≤ y) (hyx : y < x) (hx : x ≤ 25 / 128) :
    2 * x + y < capV1 y := by
  unfold capV1
  refine lt_min (lt_min ?_ ?_) ?_ <;> linarith

theorem markSquares_two {t : Fin 2 → ℝ} {T : ℝ} (h0 : 2 * t 0 < T) (h1 : t 0 + 2 * t 1 < T) :
    MarkSquares t T := by
  intro j
  fin_cases j
  · show (∑ i ∈ univ.filter (· < (0 : Fin 2)), t i) + 2 * t 0 < T
    have e : (univ.filter fun i : Fin 2 => i < 0) = ∅ := by decide
    rw [e, sum_empty]
    linarith
  · show (∑ i ∈ univ.filter (· < (1 : Fin 2)), t i) + 2 * t 1 < T
    have e : (univ.filter fun i : Fin 2 => i < 1) = {0} := by decide
    rw [e, sum_singleton]
    exact h1

theorem subsetRule_zero {t : Fin 2 → ℝ} {T : ℝ} (hT : T ≤ capV1 (t 0))
    (h : t 0 + 2 * t 1 < T) : SubsetRule t T := by
  refine ⟨{0}, singleton_nonempty _, by rwa [sum_singleton], fun j hj => ?_⟩
  have hj1 : j = 1 := by fin_cases j <;> simp_all
  subst hj1
  have e : (univ.filter fun i : Fin 2 => i < 1 ∧ i ∉ ({0} : Finset (Fin 2))) = ∅ := by decide
  rw [sum_singleton, e, sum_empty]
  linarith

theorem subsetRule_one {t : Fin 2 → ℝ} {T : ℝ} (hT : T ≤ capV1 (t 1))
    (h : t 1 + 2 * t 0 < T) : SubsetRule t T := by
  refine ⟨{1}, singleton_nonempty _, by rwa [sum_singleton], fun j hj => ?_⟩
  have hj0 : j = 0 := by fin_cases j <;> simp_all
  subst hj0
  have e : (univ.filter fun i : Fin 2 => i < 0 ∧ i ∉ ({1} : Finset (Fin 2))) = ∅ := by decide
  rw [sum_singleton, e, sum_empty]
  linarith

theorem subsetRule_univ {t : Fin 2 → ℝ} {T : ℝ} (hT : T ≤ capV1 (t 0 + t 1)) :
    SubsetRule t T :=
  ⟨univ, univ_nonempty, by rwa [Fin.sum_univ_two], fun j hj => absurd (mem_univ j) hj⟩

theorem threeVar_w1 {t : Fin 2 → ℝ} {T : ℝ} (hmu : t 0 < 25 / 128)
    (hT : T ≤ capW (t 0) (t 1) (9 / 100)) : ThreeVarRule t (9 / 100) T :=
  ⟨by norm_num, by unfold mu; exact hmu, by simpa [slotBound] using hT⟩

/-- The swapped three-variable cap is dominated: `w(x, a, b) ≤ w(x, b, a)` for
`a ≤ b ≤ 1/5`. -/
theorem capW_swap_le {x a b : ℝ} (hx : -1 ≤ x) (hab : a ≤ b) (hb : b ≤ 1 / 5) :
    capW x a b ≤ capW x b a := by
  have hA : min (min ((66 - 34 * b) / 107) (153 / 256 - 3 * b / 8)) (1 - 2 * a) ≤
      min (min ((66 - 34 * a) / 107) (153 / 256 - 3 * a / 8)) (1 - 2 * b) := by
    have h1 := min_le_left (min ((66 - 34 * b) / 107) (153 / 256 - 3 * b / 8)) (1 - 2 * a)
    have h2 := min_le_left ((66 - 34 * b) / 107) (153 / 256 - 3 * b / 8)
    have h3 := min_le_right ((66 - 34 * b) / 107) (153 / 256 - 3 * b / 8)
    refine le_min (le_min ?_ ?_) ?_ <;> linarith
  unfold capW psi
  split_ifs with h1 h2 h2
  · exact hA
  · linarith
  · linarith
  · exact le_rfl

theorem threeVar_w2 {t : Fin 2 → ℝ} {T : ℝ} (hmu : t 0 < 25 / 128) (h1 : 9 / 100 ≤ t 1)
    (h10 : t 1 < t 0) (hT : T ≤ capW (t 0) (9 / 100) (t 1)) : ThreeVarRule t (9 / 100) T :=
  threeVar_w1 hmu (hT.trans (capW_swap_le (by linarith) h1 (by linarith)))

theorem pairCap_legal (t : Fin 2 → ℝ) (h1 : 9 / 100 ≤ t 1) (h10 : t 1 < t 0)
    (h0 : t 0 < 29 / 125) (hcase : t 0 ≤ 25 / 128 ∨ t 1 < 31 / 200) :
    CapLegal t (9 / 100) (pairCap t) := by
  unfold pairCap
  split_ifs with hpos
  swap
  · left; exact le_rfl
  by_cases hhalf : pairCapRaw t ≤ 1 / 2
  · left; exact hhalf
  right
  rw [not_le] at hhalf
  set T := pairCapRaw t with hTdef
  have hsq0 : 2 * t 0 < T := by linarith
  unfold pairCapRaw at hTdef
  split_ifs at hTdef with hd
  · have hv0 : capV1 (t 0) ≤ T := by
      rw [hTdef]
      exact le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
    have h3 := three_mul_lt_capV1 hd
    have hsq1 : t 0 + 2 * t 1 < T := by linarith
    have hlt : T < 3 / 5 := by
      rw [hTdef]
      exact max_lt (max_lt (max_lt (capV1_lt _) (capV1_lt _))
        (max_lt (capV1_lt _) (capW_lt (by norm_num))))
        (max_lt (capW_lt (by linarith)) (by norm_num))
    refine ⟨hlt, markSquares_two hsq0 hsq1, ?_⟩
    rcases max_choice (max (max (capV1 (t 0)) (capV1 (t 1)))
        (max (capV1 (t 0 + t 1)) (capW (t 0) (t 1) (9 / 100))))
        (max (capW (t 0) (9 / 100) (t 1)) (1 / 2)) with e | e <;> rw [e] at hTdef
    · rcases max_choice (max (capV1 (t 0)) (capV1 (t 1)))
          (max (capV1 (t 0 + t 1)) (capW (t 0) (t 1) (9 / 100))) with e2 | e2 <;>
        rw [e2] at hTdef
      · rcases max_choice (capV1 (t 0)) (capV1 (t 1)) with e3 | e3 <;> rw [e3] at hTdef
        · exact Or.inl (subsetRule_zero hTdef.le hsq1)
        · refine Or.inl (subsetRule_one hTdef.le ?_)
          rw [hTdef]
          have := two_mul_add_lt_capV1 (by linarith) h10 hd
          linarith
      · rcases max_choice (capV1 (t 0 + t 1)) (capW (t 0) (t 1) (9 / 100)) with e3 | e3 <;>
          rw [e3] at hTdef
        · exact Or.inl (subsetRule_univ hTdef.le)
        · exact Or.inr (threeVar_w1 (lt_mu_of_capW_pos (y := t 1) (z := 9 / 100) (by norm_num) (by linarith)) hTdef.le)
    · rcases max_choice (capW (t 0) (9 / 100) (t 1)) (1 / 2) with e2 | e2 <;> rw [e2] at hTdef
      · exact Or.inr (threeVar_w2 (lt_mu_of_capW_pos (y := 9 / 100) (z := t 1) (by linarith) (by linarith)) h1 h10 hTdef.le)
      · linarith
  · have h1' : t 1 < 31 / 200 := hcase.resolve_left hd
    have hsq1 : t 0 + 2 * t 1 < T := by linarith
    have hlt : T < 3 / 5 := by
      rw [hTdef]
      exact max_lt (capV1_lt _) (by norm_num)
    refine ⟨hlt, markSquares_two hsq0 hsq1, Or.inl ?_⟩
    rcases max_choice (capV1 (t 0)) (1 / 2) with e | e <;> rw [e] at hTdef
    · exact subsetRule_zero hTdef.le hsq1
    · linarith

/-! ## Regularity of the pair cap -/

theorem pairDomain_regular (a b c d : ℝ) :
    MeasurableSet (pairDomain a b c d) ∧ Bornology.IsBounded (pairDomain a b c d) ∧
      volume (frontier (pairDomain a b c d)) = 0 := by
  have c0 : Continuous fun t : Fin 2 → ℝ => t 0 := continuous_apply 0
  have c1 : Continuous fun t : Fin 2 → ℝ => t 1 := continuous_apply 1
  have e : pairDomain a b c d = {t | a ≤ t 0} ∩ ({t | t 0 < b} ∩ ({t | c ≤ t 1} ∩
      ({t | t 1 < d} ∩ {t | t 1 < t 0}))) := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    exact (measurableSet_le measurable_const c0.measurable).inter
      ((measurableSet_lt c0.measurable measurable_const).inter
      ((measurableSet_le measurable_const c1.measurable).inter
      ((measurableSet_lt c1.measurable measurable_const).inter
      (measurableSet_lt c1.measurable c0.measurable))))
  · refine (Metric.isBounded_Icc (fun _ : Fin 2 => min a c) (fun _ => max b d)).subset ?_
    intro t ht
    obtain ⟨ha, hb, hc, hd, -⟩ := ht
    constructor <;> intro i <;> fin_cases i
    · exact (min_le_left _ _).trans ha
    · exact (min_le_right _ _).trans hc
    · exact hb.le.trans (le_max_left _ _)
    · exact hd.le.trans (le_max_right _ _)
  · rw [e]
    have f1 : volume (frontier {t : Fin 2 → ℝ | a ≤ t 0}) = 0 :=
      null_of_affine2 1 0 (-a) (Or.inl one_ne_zero) fun t ht => by
        have h := frontier_le_subset_eq continuous_const c0 ht
        simp only [Set.mem_ofPred_eq] at h
        linarith
    have f2 : volume (frontier {t : Fin 2 → ℝ | t 0 < b}) = 0 :=
      null_of_affine2 1 0 (-b) (Or.inl one_ne_zero) fun t ht => by
        have h := frontier_lt_subset_eq c0 continuous_const ht
        simp only [Set.mem_ofPred_eq] at h
        linarith
    have f3 : volume (frontier {t : Fin 2 → ℝ | c ≤ t 1}) = 0 :=
      null_of_affine2 0 1 (-c) (Or.inr one_ne_zero) fun t ht => by
        have h := frontier_le_subset_eq continuous_const c1 ht
        simp only [Set.mem_ofPred_eq] at h
        linarith
    have f4 : volume (frontier {t : Fin 2 → ℝ | t 1 < d}) = 0 :=
      null_of_affine2 0 1 (-d) (Or.inr one_ne_zero) fun t ht => by
        have h := frontier_lt_subset_eq c1 continuous_const ht
        simp only [Set.mem_ofPred_eq] at h
        linarith
    have f5 : volume (frontier {t : Fin 2 → ℝ | t 1 < t 0}) = 0 :=
      null_of_affine2 1 (-1) 0 (Or.inl one_ne_zero) fun t ht => by
        have h := frontier_lt_subset_eq c1 c0 ht
        simp only [Set.mem_ofPred_eq] at h
        linarith
    refine measure_mono_null (frontier_inter_subset' _ _) (measure_union_null f1 ?_)
    refine measure_mono_null (frontier_inter_subset' _ _) (measure_union_null f2 ?_)
    refine measure_mono_null (frontier_inter_subset' _ _) (measure_union_null f3 ?_)
    exact measure_mono_null (frontier_inter_subset' _ _) (measure_union_null f4 f5)

/-! ## Regularity of the pair cap -/

theorem measurable_capW {X : Type*} [MeasurableSpace X] {f g h : X → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hh : Measurable h) : Measurable fun x => capW (f x) (g x) (h x) := by
  unfold capW psi
  have hA : Measurable fun x =>
      min (min ((66 - 34 * h x) / 107) (153 / 256 - 3 * h x / 8)) (1 - 2 * g x) := by
    fun_prop
  exact Measurable.ite (measurableSet_le (by fun_prop) hA) hA measurable_const

theorem measurable_pairCapRaw : Measurable pairCapRaw := by
  have c0 : Measurable fun t : Fin 2 → ℝ => t 0 := measurable_pi_apply 0
  have c1 : Measurable fun t : Fin 2 → ℝ => t 1 := measurable_pi_apply 1
  have hv : Measurable capV1 := continuous_capV1.measurable
  unfold pairCapRaw
  refine Measurable.ite (measurableSet_le c0 measurable_const) ?_ ?_
  · exact (((hv.comp c0).max (hv.comp c1)).max ((hv.comp (c0.add c1)).max
      (measurable_capW c0 c1 measurable_const))).max
      ((measurable_capW c0 measurable_const c1).max measurable_const)
  · exact (hv.comp c0).max measurable_const

theorem measurable_pairCap : Measurable pairCap := by
  unfold pairCap
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_pairCapRaw)
    measurable_pairCapRaw measurable_const

theorem pairCapRaw_bounds (t : Fin 2 → ℝ) (h : 0 ≤ t 1) :
    1 / 2 ≤ pairCapRaw t ∧ pairCapRaw t < 3 / 5 := by
  unfold pairCapRaw
  split_ifs
  · exact ⟨le_max_of_le_right (le_max_right _ _),
      max_lt (max_lt (max_lt (capV1_lt _) (capV1_lt _))
        (max_lt (capV1_lt _) (capW_lt (by norm_num))))
        (max_lt (capW_lt h) (by norm_num))⟩
  · exact ⟨le_max_right _ _, max_lt (capV1_lt _) (by norm_num)⟩

theorem pairCap_bounds (t : Fin 2 → ℝ) (h : 0 ≤ t 1) :
    1 / 2 ≤ pairCap t ∧ pairCap t < 3 / 5 := by
  unfold pairCap
  split_ifs
  · exact pairCapRaw_bounds t h
  · constructor <;> norm_num

theorem continuousAt_capW {X : Type*} [TopologicalSpace X] {f g h : X → ℝ} {x : X}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hne : (1 + f x) / 2 ≠
      min (min ((66 - 34 * h x) / 107) (153 / 256 - 3 * h x / 8)) (1 - 2 * g x)) :
    ContinuousAt (fun y => capW (f y) (g y) (h y)) x := by
  unfold capW psi
  have hA : Continuous fun y =>
      min (min ((66 - 34 * h y) / 107) (153 / 256 - 3 * h y / 8)) (1 - 2 * g y) := by
    fun_prop
  exact continuousAt_ite_le (by fun_prop : Continuous fun y => (1 + f y) / 2).continuousAt
    hA.continuousAt hA.continuousAt continuousAt_const hne

theorem ne_capW {y a b c : ℝ}
    (hA : y ≠ min (min ((66 - 34 * c) / 107) (153 / 256 - 3 * c / 8)) (1 - 2 * b))
    (h0 : y ≠ 0) : y ≠ capW a b c := by
  unfold capW psi
  split_ifs <;> assumption

/-- Affine walls of `pairCap`: switch of the `t₀ ≤ d₀` branch, the `ψ` thresholds inside
the two `w` caps, and the positivity threshold `T = t₀ + t₁ + 2α` against every affine
piece of the raw cap. -/
def pairWalls : Set (Fin 2 → ℝ) :=
  {t | 1 * t 0 + 0 * t 1 + -(25 / 128) = 0} ∪
  {t | 1 / 2 * t 0 + 0 * t 1 + (1 / 2 - (66 - 34 * (9 / 100)) / 107) = 0} ∪
  {t | 1 / 2 * t 0 + 0 * t 1 + (1 / 2 - (153 / 256 - 3 * (9 / 100) / 8)) = 0} ∪
  {t | 1 / 2 * t 0 + 2 * t 1 + (1 / 2 - 1) = 0} ∪
  {t | 1 / 2 * t 0 + 34 / 107 * t 1 + (1 / 2 - 66 / 107) = 0} ∪
  {t | 1 / 2 * t 0 + 3 / 8 * t 1 + (1 / 2 - 153 / 256) = 0} ∪
  {t | 1 / 2 * t 0 + 0 * t 1 + (1 / 2 - (1 - 2 * (9 / 100))) = 0} ∪
  {t | 1 / 2 * t 0 + 1 * t 1 + (2 * (9 / 100) - 1 / 2) = 0} ∪
  {t | (1 + 34 / 39) * t 0 + 1 * t 1 + (2 * (9 / 100) - 32 / 39) = 0} ∪
  {t | 5 / 2 * t 0 + 1 * t 1 + (2 * (9 / 100) - 57 / 64) = 0} ∪
  {t | 1 * t 0 + 1 / 2 * t 1 + (2 * (9 / 100) - 1 / 2) = 0} ∪
  {t | 1 * t 0 + (1 + 34 / 39) * t 1 + (2 * (9 / 100) - 32 / 39) = 0} ∪
  {t | 1 * t 0 + 5 / 2 * t 1 + (2 * (9 / 100) - 57 / 64) = 0} ∪
  {t | 1 / 2 * t 0 + 1 / 2 * t 1 + (2 * (9 / 100) - 1 / 2) = 0} ∪
  {t | (1 + 34 / 39) * t 0 + (1 + 34 / 39) * t 1 + (2 * (9 / 100) - 32 / 39) = 0} ∪
  {t | 5 / 2 * t 0 + 5 / 2 * t 1 + (2 * (9 / 100) - 57 / 64) = 0} ∪
  {t | 1 * t 0 + 1 * t 1 + (2 * (9 / 100) - (66 - 34 * (9 / 100)) / 107) = 0} ∪
  {t | 1 * t 0 + 1 * t 1 + (2 * (9 / 100) - (153 / 256 - 3 * (9 / 100) / 8)) = 0} ∪
  {t | 1 * t 0 + 3 * t 1 + (2 * (9 / 100) - 1) = 0} ∪
  {t | 1 * t 0 + 1 * t 1 + 2 * (9 / 100) = 0} ∪
  {t | 1 * t 0 + (1 + 34 / 107) * t 1 + (2 * (9 / 100) - 66 / 107) = 0} ∪
  {t | 1 * t 0 + (1 + 3 / 8) * t 1 + (2 * (9 / 100) - 153 / 256) = 0} ∪
  {t | 1 * t 0 + 1 * t 1 + (2 * (9 / 100) - (1 - 2 * (9 / 100))) = 0} ∪
  {t | 1 * t 0 + 1 * t 1 + (2 * (9 / 100) - 1 / 2) = 0}

theorem isClosed_pairWalls : IsClosed pairWalls := by
  unfold pairWalls
  repeat' apply IsClosed.union
  all_goals exact isClosed_eq (by fun_prop) continuous_const

theorem volume_pairWalls : volume pairWalls = 0 := by
  unfold pairWalls
  repeat' apply measure_union_null
  all_goals exact volume_affine2_eq_zero _ _ _ (Or.inl (by norm_num))

theorem continuousAt_pairCap {x : Fin 2 → ℝ} (hx : x ∉ pairWalls) : ContinuousAt pairCap x := by
  unfold pairWalls at hx
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, and_assoc] at hx
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24⟩ := hx
  have c0 : Continuous fun t : Fin 2 → ℝ => t 0 := continuous_apply 0
  have c1 : Continuous fun t : Fin 2 → ℝ => t 1 := continuous_apply 1
  have hv0 : Continuous fun t : Fin 2 → ℝ => capV1 (t 0) := continuous_capV1.comp c0
  have hv1 : Continuous fun t : Fin 2 → ℝ => capV1 (t 1) := continuous_capV1.comp c1
  have hvP : Continuous fun t : Fin 2 → ℝ => capV1 (t 0 + t 1) :=
    continuous_capV1.comp (c0.add c1)
  have hw1 : ContinuousAt (fun t : Fin 2 → ℝ => capW (t 0) (t 1) (9 / 100)) x := by
    refine continuousAt_capW c0 c1 continuous_const ?_
    refine ne_min_of_ne (ne_min_of_ne ?_ ?_) ?_ <;>
    · intro h
      first
        | exact h2 (by linarith) | exact h3 (by linarith) | exact h4 (by linarith)
  have hw2 : ContinuousAt (fun t : Fin 2 → ℝ => capW (t 0) (9 / 100) (t 1)) x := by
    refine continuousAt_capW c0 continuous_const c1 ?_
    refine ne_min_of_ne (ne_min_of_ne ?_ ?_) ?_ <;>
    · intro h
      first
        | exact h5 (by linarith) | exact h6 (by linarith) | exact h7 (by linarith)
  have hraw : ContinuousAt pairCapRaw x := by
    unfold pairCapRaw
    refine continuousAt_ite_le c0.continuousAt continuousAt_const ?_
      ((hv0.max continuous_const).continuousAt) ?_
    · exact ((hv0.continuousAt.max hv1.continuousAt).max (hvP.continuousAt.max hw1)).max
        (hw2.max continuousAt_const)
    · intro h
      exact h1 (by linarith)
  have hne : x 0 + x 1 + 2 * (9 / 100) ≠ pairCapRaw x := by
    unfold pairCapRaw
    split_ifs
    · refine ne_max_of_ne (ne_max_of_ne (ne_max_of_ne ?_ ?_) (ne_max_of_ne ?_ (ne_capW ?_ ?_)))
        (ne_max_of_ne (ne_capW ?_ ?_) ?_)
      all_goals
        try (refine ne_min_of_ne (ne_min_of_ne ?_ ?_) ?_)
      all_goals
        intro h
        first
          | exact h8 (by linarith) | exact h9 (by linarith) | exact h10 (by linarith)
          | exact h11 (by linarith) | exact h12 (by linarith) | exact h13 (by linarith)
          | exact h14 (by linarith) | exact h15 (by linarith) | exact h16 (by linarith)
          | exact h17 (by linarith) | exact h18 (by linarith) | exact h19 (by linarith)
          | exact h20 (by linarith) | exact h21 (by linarith) | exact h22 (by linarith)
          | exact h23 (by linarith) | exact h24 (by linarith)
    · refine ne_max_of_ne (ne_min_of_ne (ne_min_of_ne ?_ ?_) ?_) ?_
      all_goals
        intro h
        first
          | exact h8 (by linarith) | exact h9 (by linarith) | exact h10 (by linarith)
          | exact h24 (by linarith)
  unfold pairCap
  exact continuousAt_ite_lt (by fun_prop : Continuous fun t : Fin 2 → ℝ =>
    t 0 + t 1 + 2 * (9 / 100)).continuousAt hraw hraw continuousAt_const hne

theorem pairCap_regular (a b c d : ℝ) (hc : 0 ≤ c) : Measurable pairCap ∧
    (∃ C, ∀ t ∈ pairDomain a b c d, |pairCap t| ≤ C) ∧
    ∃ W : Set (Fin 2 → ℝ), IsClosed W ∧ volume W = 0 ∧
      ContinuousOn pairCap (closure (pairDomain a b c d) \ W) := by
  refine ⟨measurable_pairCap, ⟨1, fun t ht => ?_⟩, pairWalls, isClosed_pairWalls,
    volume_pairWalls, fun x hx => (continuousAt_pairCap hx.2).continuousWithinAt⟩
  have h := pairCap_bounds t (hc.trans ht.2.2.1)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- `MarkedData` of a pair term with the cap `pairCap`, for `t₀ < σ`, `t₁ ∈ [α, d₀)`. -/
noncomputable def pairData (a b c d : ℝ) (hc : 9 / 100 ≤ c) (hb : b ≤ 29 / 125)
    (_hd : d ≤ 25 / 128) (hcase : b ≤ 25 / 128 ∨ d ≤ 31 / 200) : MarkedData 2 where
  D := pairDomain a b c d
  z := constCut (9 / 100)
  T := pairCap
  h := 9 / 100
  h_pos := by norm_num
  measurableSet_D := (pairDomain_regular a b c d).1
  bounded_D := (pairDomain_regular a b c d).2.1
  frontier_null := (pairDomain_regular a b c d).2.2
  measurable_z := measurable_const
  continuousOn_z := continuousOn_const
  walls := (pairCap_regular a b c d (by linarith)).2.2
  measurable_T := (pairCap_regular a b c d (by linarith)).1
  bounded_T := (pairCap_regular a b c d (by linarith)).2.1
  decreasing := fun t ht i j hij => by
    have h10 : t 1 < t 0 := ht.2.2.2.2
    fin_cases i <;> fin_cases j <;> simp_all
  marks_ge := fun t ht i => by
    have h1 : c ≤ t 1 := ht.2.2.1
    have h10 : t 1 < t 0 := ht.2.2.2.2
    fin_cases i
    · simp only [Fin.zero_eta]; linarith
    · simp only [Fin.mk_one]; linarith
  marks_le := fun t ht i => by
    have h0 : t 0 < b := ht.2.1
    have h10 : t 1 < t 0 := ht.2.2.2.2
    fin_cases i
    · simp only [Fin.zero_eta]; linarith
    · simp only [Fin.mk_one]; linarith
  cutoff_ge := fun _ _ => le_rfl
  cutoff_le := fun t ht i => by
    have h1 : c ≤ t 1 := ht.2.2.1
    have h10 : t 1 < t 0 := ht.2.2.2.2
    change 9 / 100 ≤ t i
    fin_cases i
    · simp only [Fin.zero_eta]; linarith
    · simp only [Fin.mk_one]; linarith
  legal := fun t ht => pairCap_legal t (hc.trans ht.2.2.1) ht.2.2.2.2
    (ht.2.1.trans_le hb) (hcase.imp (fun h => (ht.2.1.trans_le h).le)
      (fun h => ht.2.2.2.1.trans_le h))

/-! ## Numerical certificates (V7 Table 1; `components.py`, mesh 32000) -/

theorem cert_s4 : upperDensity (singleDomain (25 / 128) (1 / 4)) (constCut (9 / 100))
    (fun t => singleCap (t 0)) ≤ transcriptEndpoints.s4 := by
  exact cert_s4_core

theorem cert_s5 : upperDensity (singleDomain (1 / 4) (57 / 224)) (constCut (9 / 100))
    (fun t => singleCap (t 0)) ≤ transcriptEndpoints.s5 := by
  exact cert_s5_core

theorem cert_s6 : upperDensity (singleDomain (57 / 224) (29 / 100)) (constCut (9 / 100))
    (fun t => singleCap (t 0)) ≤ transcriptEndpoints.s6 := by
  exact cert_s6_core

theorem cert_s7 : upperDensity (singleDomain (25 / 128) (29 / 125)) (constCut (9 / 100))
    (fun t => singleCap (t 0)) ≤ transcriptEndpoints.s7 := by
  exact cert_s7_core

theorem cert_s10 : transcriptEndpoints.s10 ≤
    lowerDensity (pairDomain (25 / 128) (29 / 125) (9 / 100) (31 / 200)) (constCut (9 / 100))
      pairCap := by
  exact cert_s10_core measurable_pairCap fun t ht => (pairCap_bounds t ht).2

theorem cert_sBB : transcriptEndpoints.sBB ≤
    lowerDensity (pairDomain (31 / 200) (25 / 128) (31 / 200) (25 / 128)) (constCut (9 / 100))
      pairCap := by
  exact cert_sBB_core measurable_pairCap fun t ht => (pairCap_bounds t ht).2

/-! ## The eleven directed bounds -/

theorem s4_upper (hT : MarkedTransferDraft) :
    AsymptoticUpper (sieveNormalizedMark 3) transcriptEndpoints.s4 :=
  upper_of_transfer_le hT (singleData (25 / 128) (1 / 4) (by norm_num) (by norm_num))
    (fun _ hN he => sieveNormalizedMark_single hN he 3 _ _ (by norm_num) (fun _ => rfl))
    (singleData_residual _ _ _ _ (by norm_num)) cert_s4

theorem s5_upper (hT : MarkedTransferDraft) :
    AsymptoticUpper (sieveNormalizedMark 4) transcriptEndpoints.s5 :=
  upper_of_transfer_le hT (singleData (1 / 4) (57 / 224) (by norm_num) (by norm_num))
    (fun _ hN he => sieveNormalizedMark_single hN he 4 _ _ (by norm_num) (fun _ => rfl))
    (singleData_residual _ _ _ _ (by norm_num)) cert_s5

theorem s6_upper (hT : MarkedTransferDraft) :
    AsymptoticUpper (sieveNormalizedMark 5) transcriptEndpoints.s6 :=
  upper_of_transfer_le hT (singleData (57 / 224) (29 / 100) (by norm_num) (by norm_num))
    (fun _ hN he => sieveNormalizedMark_single hN he 5 _ _ (by norm_num) (fun _ => rfl))
    (singleData_residual _ _ _ _ (by norm_num)) cert_s6

theorem s7_upper (hT : MarkedTransferDraft) :
    AsymptoticUpper (sieveNormalizedMark 6) transcriptEndpoints.s7 :=
  upper_of_transfer_le hT (singleData (25 / 128) (29 / 125) (by norm_num) (by norm_num))
    (fun _ hN he => sieveNormalizedMark_single hN he 6 _ _ (by norm_num) (fun _ => rfl))
    (singleData_residual _ _ _ _ (by norm_num)) cert_s7

theorem s10_lower (hT : MarkedTransferDraft) :
    AsymptoticLower (sieveNormalizedMark 9) transcriptEndpoints.s10 :=
  lower_of_transfer_ge hT (pairData (25 / 128) (29 / 125) (9 / 100) (31 / 200)
      (by norm_num) (by norm_num) (by norm_num) (Or.inr (by norm_num)))
    (fun _ hN he => sieveNormalizedMark_pairProduct hN he 9 _ _ _ _ (by norm_num) (by norm_num)
      (fun _ => rfl)) cert_s10

theorem sBB_lower (hT : MarkedTransferDraft) :
    AsymptoticLower (sieveNormalizedMark 10) transcriptEndpoints.sBB :=
  lower_of_transfer_ge hT (pairData (31 / 200) (25 / 128) (31 / 200) (25 / 128)
      (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)))
    (fun _ hN he => sieveNormalizedMark_pairSame hN he 10 _ _ (by norm_num) (fun _ => rfl))
    cert_sBB

end Goldbach1745928.V7.Weight
