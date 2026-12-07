import Goldbach1745928.V7.Upper.BoxTerms

/-! # Helpers for `siftCount_expand` (BoxBuchstab.lean): nested Buchstab sums
as sums over mark tuples -/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Upper

open Transfer Buchstab

section Facts

variable {N : ℕ} (hN : 2 ≤ N)
include hN

theorem logN_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)

theorem rpow_le_iff {q : ℕ} (hq : 0 < q) (a : ℝ) :
    (N : ℝ) ^ a ≤ q ↔ a ≤ Real.log q / Real.log N := by
  have hN0 : (0 : ℝ) < N := by positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [← Real.log_le_log_iff (by positivity) hq0, Real.log_rpow hN0, le_div_iff₀ (logN_pos hN)]

theorem lt_rpow_iff {q : ℕ} (hq : 0 < q) (a : ℝ) :
    (q : ℝ) < (N : ℝ) ^ a ↔ Real.log q / Real.log N < a := by
  rw [← not_le, rpow_le_iff hN hq, not_le]

theorem rpow_expVec {q : ℕ} (hq : 0 < q) : (N : ℝ) ^ (Real.log q / Real.log N) = q := by
  have hN0 : (0 : ℝ) < N := by positivity
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Real.rpow_def_of_pos hN0, mul_div_cancel₀ _ (logN_pos hN).ne', Real.exp_log hq0]

theorem natCast_eq_rpow {q : ℕ} (hq : 0 < q) : (q : ℝ) = (N : ℝ) ^ (Real.log q / Real.log N) :=
  (rpow_expVec hN hq).symm

/-- Membership in a Buchstab interval with power cutoffs, in exponent form. -/
theorem mem_interval_rpow {q : ℕ} (a c : ℝ) :
    q ∈ interval (allowedPrimes N) ((N : ℝ) ^ a) ((N : ℝ) ^ c) ↔
      q ∈ allowedPrimes N ∧ a ≤ Real.log q / Real.log N ∧ Real.log q / Real.log N < c := by
  unfold interval
  rw [mem_filter]
  constructor
  · rintro ⟨hq, h1, h2⟩
    have hq0 : 0 < q := (mem_filter.mp hq).2.1.pos
    exact ⟨hq, (rpow_le_iff hN hq0 a).mp h1, (lt_rpow_iff hN hq0 c).mp h2⟩
  · rintro ⟨hq, h1, h2⟩
    have hq0 : 0 < q := (mem_filter.mp hq).2.1.pos
    exact ⟨hq, (rpow_le_iff hN hq0 a).mpr h1, (lt_rpow_iff hN hq0 c).mpr h2⟩

end Facts

theorem allowed_pos {N q : ℕ} (hq : q ∈ allowedPrimes N) : 0 < q := (mem_filter.mp hq).2.1.pos

theorem allowed_prime {N q : ℕ} (hq : q ∈ allowedPrimes N) : q.Prime := (mem_filter.mp hq).2.1

/-- The inner interval up to a prime `p`, rewritten with a power cutoff. -/
theorem interval_natCast {N : ℕ} (hN : 2 ≤ N) (a : ℝ) {p : ℕ} (hp : 0 < p) :
    interval (allowedPrimes N) ((N : ℝ) ^ a) (p : ℝ) =
      interval (allowedPrimes N) ((N : ℝ) ^ a) ((N : ℝ) ^ (Real.log p / Real.log N)) := by
  rw [rpow_expVec hN hp]

theorem markTuples_inter {N r : ℕ} (D X : Set (Fin r → ℝ)) :
    markTuples N (D ∩ X) = (markTuples N D).filter fun ℓ => expVec N ℓ ∈ X := by
  ext ℓ; simp [markTuples, and_assoc]

theorem markTuples_diff {N r : ℕ} (D X : Set (Fin r → ℝ)) :
    markTuples N (D \ X) = (markTuples N D).filter fun ℓ => expVec N ℓ ∉ X := by
  ext ℓ; simp [markTuples, and_assoc]

theorem prod_dvd_iff_of_primes {r : ℕ} {ℓ : Fin r → ℕ} (hp : ∀ i, (ℓ i).Prime)
    (hinj : Function.Injective ℓ) (n : ℕ) : (∏ i, ℓ i) ∣ n ↔ ∀ i, ℓ i ∣ n := by
  constructor
  · intro h i; exact (Finset.dvd_prod_of_mem ℓ (mem_univ i)).trans h
  · intro h
    have hz : (∏ i, ((ℓ i : ℕ) : ℤ)) ∣ (n : ℤ) := by
      refine Fintype.prod_dvd_of_coprime (s := fun i => ((ℓ i : ℕ) : ℤ)) ?_
        fun i => Int.natCast_dvd_natCast.mpr (h i)
      intro i j hij
      exact Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hp i) (hp j)).mpr (hinj.ne hij))
    rw [← Nat.cast_prod] at hz
    exact Int.natCast_dvd_natCast.mp hz

theorem expVec_lt_iff {N : ℕ} (hN : 2 ≤ N) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Real.log q / Real.log N < Real.log p / Real.log N ↔ q < p := by
  rw [div_lt_div_iff_of_pos_right (logN_pos hN), Real.log_lt_log_iff (by positivity) (by positivity)]
  exact_mod_cast Iff.rfl

theorem mem_markTuples_iff {N r : ℕ} (hN : 2 ≤ N) (D : Set (Fin r → ℝ)) (ℓ : Fin r → ℕ) :
    ℓ ∈ markTuples N D ↔ (∀ i, ℓ i ∈ allowedPrimes N) ∧ StrictAnti (expVec N ℓ) ∧ expVec N ℓ ∈ D := by
  unfold markTuples
  rw [mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun i j hij => ?_, h3⟩
    exact (expVec_lt_iff hN (allowed_pos (h1 i)) (allowed_pos (h1 j))).mpr (h2 hij)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun i j hij => ?_, h3⟩
    exact (expVec_lt_iff hN (allowed_pos (h1 i)) (allowed_pos (h1 j))).mp (h2 hij)

theorem sum_rank2 {N : ℕ} (hN : 2 ≤ N) (a c : ℝ) (f : (Fin 2 → ℕ) → ℝ) :
    ∑ p ∈ interval (allowedPrimes N) ((N : ℝ) ^ a) ((N : ℝ) ^ c),
      ∑ q ∈ interval (allowedPrimes N) ((N : ℝ) ^ a) (p : ℝ), f ![p, q] =
    ∑ ℓ ∈ markTuples N {t : Fin 2 → ℝ | a ≤ t 1 ∧ t 1 < t 0 ∧ t 0 < c}, f ℓ := by
  rw [sum_sigma']
  refine sum_nbij' (fun x => ![x.1, x.2]) (fun ℓ => ⟨ℓ 0, ℓ 1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, q⟩ hx
    simp only [mem_sigma] at hx
    obtain ⟨hp, hq⟩ := hx
    rw [mem_interval_rpow hN] at hp
    rw [interval_natCast hN a (allowed_pos hp.1), mem_interval_rpow hN] at hq
    simp only [mem_markTuples_iff hN, Fin.strictAnti_iff_succ_lt]
    simp [Fin.forall_fin_succ, expVec, *]
  · intro ℓ hℓ
    simp only [mem_markTuples_iff hN, Fin.strictAnti_iff_succ_lt] at hℓ
    simp only [mem_sigma]
    rw [mem_interval_rpow hN, interval_natCast hN a (allowed_pos (hℓ.1 0)), mem_interval_rpow hN]
    simp [Fin.forall_fin_succ, expVec] at hℓ
    casesm* _ ∧ _
    and_intros <;> first | assumption | linarith
  · rintro ⟨p, q⟩ _; rfl
  · intro ℓ _; funext i; fin_cases i <;> rfl
  · intro _ _; rfl

theorem sum_rank1 {N : ℕ} (hN : 2 ≤ N) (a c : ℝ) (f : (Fin 1 → ℕ) → ℝ) :
    ∑ p ∈ interval (allowedPrimes N) ((N : ℝ) ^ a) ((N : ℝ) ^ c), f ![p] =
    ∑ ℓ ∈ markTuples N {t : Fin 1 → ℝ | a ≤ t 0 ∧ t 0 < c}, f ℓ := by
  refine sum_nbij' (fun p => ![p]) (fun ℓ => ℓ 0) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rw [mem_interval_rpow hN] at hp
    simp only [mem_markTuples_iff hN, Fin.strictAnti_iff_succ_lt]
    simp [expVec] at hp ⊢
    casesm* _ ∧ _
    and_intros <;> assumption
  · intro ℓ hℓ
    simp only [mem_markTuples_iff hN, Fin.strictAnti_iff_succ_lt] at hℓ
    rw [mem_interval_rpow hN]
    simp [Fin.forall_fin_succ, expVec] at hℓ
    casesm* _ ∧ _
    and_intros <;> assumption
  · intro p _; rfl
  · intro ℓ _; funext i; fin_cases i; rfl
  · intro _ _; rfl

theorem sum_rank3 {N : ℕ} (hN : 2 ≤ N) (a c : ℝ) (f : (Fin 3 → ℕ) → ℝ) :
    ∑ p ∈ interval (allowedPrimes N) ((N : ℝ) ^ a) ((N : ℝ) ^ c),
      ∑ q ∈ interval (allowedPrimes N) ((N : ℝ) ^ a) (p : ℝ),
        ∑ r ∈ interval (allowedPrimes N) ((N : ℝ) ^ a) (q : ℝ), f ![p, q, r] =
    ∑ ℓ ∈ markTuples N {t : Fin 3 → ℝ | a ≤ t 2 ∧ t 2 < t 1 ∧ t 1 < t 0 ∧ t 0 < c}, f ℓ := by
  conv_lhs => enter [2, p]; rw [sum_sigma']
  rw [sum_sigma']
  refine sum_nbij' (fun x => ![x.1, x.2.1, x.2.2]) (fun ℓ => ⟨ℓ 0, ℓ 1, ℓ 2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, q, r⟩ hx
    simp only [mem_sigma] at hx
    obtain ⟨hp, hq, hr⟩ := hx
    rw [mem_interval_rpow hN] at hp
    rw [interval_natCast hN a (allowed_pos hp.1), mem_interval_rpow hN] at hq
    rw [interval_natCast hN a (allowed_pos hq.1), mem_interval_rpow hN] at hr
    simp only [mem_markTuples_iff hN, Fin.strictAnti_iff_succ_lt]
    simp [Fin.forall_fin_succ, expVec] at hp hq hr ⊢
    casesm* _ ∧ _
    and_intros <;> assumption
  · intro ℓ hℓ
    simp only [mem_markTuples_iff hN, Fin.strictAnti_iff_succ_lt] at hℓ
    simp only [mem_sigma]
    rw [mem_interval_rpow hN, interval_natCast hN a (allowed_pos (hℓ.1 0)), mem_interval_rpow hN,
      interval_natCast hN a (allowed_pos (hℓ.1 1)), mem_interval_rpow hN]
    simp [Fin.forall_fin_succ, expVec] at hℓ
    casesm* _ ∧ _
    and_intros <;> first | assumption | linarith
  · rintro ⟨p, q, r⟩ _; rfl
  · intro ℓ _; funext i; fin_cases i <;> rfl
  · intro _ _; rfl

theorem sum_rank4 {N : ℕ} (hN : 2 ≤ N) (a c : ℝ) (f : (Fin 4 → ℕ) → ℝ) :
    ∑ p ∈ interval (allowedPrimes N) ((N : ℝ) ^ a) ((N : ℝ) ^ c),
      ∑ q ∈ interval (allowedPrimes N) ((N : ℝ) ^ a) (p : ℝ),
        ∑ r ∈ interval (allowedPrimes N) ((N : ℝ) ^ a) (q : ℝ),
          ∑ s ∈ interval (allowedPrimes N) ((N : ℝ) ^ a) (r : ℝ), f ![p, q, r, s] =
    ∑ ℓ ∈ markTuples N {t : Fin 4 → ℝ | a ≤ t 3 ∧ t 3 < t 2 ∧ t 2 < t 1 ∧ t 1 < t 0 ∧ t 0 < c},
      f ℓ := by
  conv_lhs => enter [2, p, 2, q]; rw [sum_sigma']
  conv_lhs => enter [2, p]; rw [sum_sigma']
  rw [sum_sigma']
  refine sum_nbij' (fun x => ![x.1, x.2.1, x.2.2.1, x.2.2.2])
    (fun ℓ => ⟨ℓ 0, ℓ 1, ℓ 2, ℓ 3⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨p, q, r, s⟩ hx
    simp only [mem_sigma] at hx
    obtain ⟨hp, hq, hr, hs⟩ := hx
    rw [mem_interval_rpow hN] at hp
    rw [interval_natCast hN a (allowed_pos hp.1), mem_interval_rpow hN] at hq
    rw [interval_natCast hN a (allowed_pos hq.1), mem_interval_rpow hN] at hr
    rw [interval_natCast hN a (allowed_pos hr.1), mem_interval_rpow hN] at hs
    simp only [mem_markTuples_iff hN, Fin.strictAnti_iff_succ_lt]
    simp [Fin.forall_fin_succ, expVec] at hp hq hr hs ⊢
    casesm* _ ∧ _
    and_intros <;> assumption
  · intro ℓ hℓ
    simp only [mem_markTuples_iff hN, Fin.strictAnti_iff_succ_lt] at hℓ
    simp only [mem_sigma]
    rw [mem_interval_rpow hN, interval_natCast hN a (allowed_pos (hℓ.1 0)), mem_interval_rpow hN,
      interval_natCast hN a (allowed_pos (hℓ.1 1)), mem_interval_rpow hN,
      interval_natCast hN a (allowed_pos (hℓ.1 2)), mem_interval_rpow hN]
    simp [Fin.forall_fin_succ, expVec] at hℓ
    casesm* _ ∧ _
    and_intros <;> first | assumption | linarith
  · rintro ⟨p, q, r, s⟩ _; rfl
  · intro ℓ _; funext i; fin_cases i <;> rfl
  · intro _ _; rfl

theorem markTuples_rank0 (N : ℕ) : markTuples N (Set.univ : Set (Fin 0 → ℝ)) = {Fin.elim0} := by
  ext ℓ
  simp only [markTuples, mem_filter, Fintype.mem_piFinset, mem_singleton]
  constructor
  · intro _; funext i; exact i.elim0
  · rintro rfl
    exact ⟨fun i => i.elim0, fun i => i.elim0, Set.mem_univ _⟩

end Goldbach1745928.V7.Upper
