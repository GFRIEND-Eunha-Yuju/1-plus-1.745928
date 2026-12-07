import Goldbach1745928.V7.Transfer.Tree
import Goldbach1745928.Buchstab

/-!
# V7 §3, lower half: the Buchstab step for marked counts

For a mark domain `K`, a cutoff `z` with `ξ ≤ z ≤ t_i`, and the derived rank-`r+1`
domain `D' = {(t, y) : t ∈ K, ξ ≤ y < z(t)}` with cutoff `y`,
`markCount(K, ξ) = markCount(K, z) + markCount(D', y)` exactly.
This reduces lower bounds to a fundamental-lemma lower bound at the small cutoff
`ξ` and an upper bound for the derived term.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-- The derived domain `{(t, y) : t ∈ K, ξ ≤ y < z(t)}` in `Fin (r+1) → ℝ`
(the new mark is the last coordinate). -/
def derivedD {r : ℕ} (K : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ) (ξ : ℝ) :
    Set (Fin (r + 1) → ℝ) :=
  {t' | Fin.init t' ∈ K ∧ ξ ≤ t' (Fin.last r) ∧ t' (Fin.last r) < z (Fin.init t')}

/-- The derived cutoff: the new (smallest) mark. -/
def lastCoord {r : ℕ} : (Fin (r + 1) → ℝ) → ℝ := fun t' => t' (Fin.last r)

theorem strictAnti_snoc_iff {α : Type*} [Preorder α] {r : ℕ} (ℓ : Fin r → α) (q : α) :
    StrictAnti (Fin.snoc ℓ q : Fin (r + 1) → α) ↔ StrictAnti ℓ ∧ ∀ i, q < ℓ i := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun i => ?_⟩
    · have := h (Fin.castSucc_lt_castSucc_iff.mpr hab)
      simpa using this
    · have := h (Fin.castSucc_lt_last i)
      simpa using this
  · rintro ⟨h, hq⟩ a b hab
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (lt_irrefl _)
      | cast a => simpa using hq a
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_lt.mpr (Fin.le_last _))
      | cast a =>
        have hab' : a < b := Fin.castSucc_lt_castSucc_iff.mp hab
        simpa using h hab'

theorem expVec_snoc {r : ℕ} (N : ℕ) (ℓ : Fin r → ℕ) (q : ℕ) :
    expVec N (Fin.snoc ℓ q : Fin (r + 1) → ℕ) =
      Fin.snoc (expVec N ℓ) (Real.log q / Real.log N) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [expVec]
  | cast i => simp [expVec]

theorem rpow_logDiv {N q : ℕ} (hN : 1 < N) (hq : 0 < q) :
    (N : ℝ) ^ (Real.log q / Real.log N) = q := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (zero_lt_one.trans hN)
  have hlN : Real.log N ≠ 0 := by
    have : (1 : ℝ) < N := by exact_mod_cast hN
    exact (Real.log_pos this).ne'
  rw [Real.rpow_def_of_pos hN', mul_div_cancel₀ _ hlN, Real.exp_log (by exact_mod_cast hq)]

theorem le_rpow_iff_logDiv {N q : ℕ} (hN : 1 < N) (hq : 0 < q) (a : ℝ) :
    (N : ℝ) ^ a ≤ q ↔ a ≤ Real.log q / Real.log N := by
  have h1 : (1 : ℝ) < N := by exact_mod_cast hN
  conv_lhs => rw [← rpow_logDiv hN hq]
  exact Real.rpow_le_rpow_left_iff h1

theorem lt_rpow_iff_logDiv {N q : ℕ} (hN : 1 < N) (hq : 0 < q) (a : ℝ) :
    (q : ℝ) < (N : ℝ) ^ a ↔ Real.log q / Real.log N < a := by
  have h1 : (1 : ℝ) < N := by exact_mod_cast hN
  conv_lhs => rw [← rpow_logDiv hN hq]
  exact Real.rpow_lt_rpow_left_iff h1

theorem mem_allowed_pos {N q : ℕ} (hq : q ∈ allowedPrimes N) : 0 < q :=
  (Finset.mem_filter.mp hq).2.1.pos

theorem mem_allowed_prime {N q : ℕ} (hq : q ∈ allowedPrimes N) : q.Prime :=
  (Finset.mem_filter.mp hq).2.1

theorem mem_markTuples {r : ℕ} {N : ℕ} {D : Set (Fin r → ℝ)} {ℓ : Fin r → ℕ} :
    ℓ ∈ markTuples N D ↔ (∀ i, ℓ i ∈ allowedPrimes N) ∧ StrictAnti ℓ ∧ expVec N ℓ ∈ D := by
  simp [markTuples, Fintype.mem_piFinset]

/-- Marks are at least `N^z`: `ℓ_i = N^{t_i} ≥ N^{z(t)}`. -/
theorem rpow_le_mark {r : ℕ} {N : ℕ} (hN : 1 < N) {K : Set (Fin r → ℝ)}
    {z : (Fin r → ℝ) → ℝ} (hK : ∀ t ∈ K, ∀ i, z t ≤ t i) {ℓ : Fin r → ℕ}
    (hℓ : ℓ ∈ markTuples N K) (i : Fin r) : (N : ℝ) ^ z (expVec N ℓ) ≤ ℓ i := by
  obtain ⟨ha, -, hD⟩ := mem_markTuples.mp hℓ
  exact (le_rpow_iff_logDiv hN (mem_allowed_pos (ha i)) _).mpr (hK _ hD i)

/-- One mark tuple: the Buchstab step multiplied by `1[∏ℓ ∣ n]`. -/
theorem ite_buchstab {N : ℕ} {w z : ℝ} (hwz : w ≤ z) (a n : ℕ) :
    (if a ∣ n ∧ Buchstab.survives (allowedPrimes N) w n then (1 : ℝ) else 0) =
      (if a ∣ n ∧ Buchstab.survives (allowedPrimes N) z n then (1 : ℝ) else 0) +
        ∑ q ∈ Buchstab.interval (allowedPrimes N) w z,
          (if a ∣ n ∧ q ∣ n ∧ Buchstab.survives (allowedPrimes N) q n then (1 : ℝ) else 0) := by
  have hb := congrArg (Nat.cast : ℕ → ℝ) (Buchstab.pointwise (primes := allowedPrimes N) hwz n)
  push_cast [Buchstab.sifted, Buchstab.child, Nat.cast_ite, Nat.cast_sum] at hb
  by_cases hA : a ∣ n
  · simp only [hA, true_and]
    rw [hb]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q ∣ n <;> simp [hq]
  · simp [hA]

theorem coprime_of_lt_marks {r : ℕ} {N : ℕ} {ℓ : Fin r → ℕ} (hℓ : ∀ i, ℓ i ∈ allowedPrimes N)
    {q : ℕ} (hq : q.Prime) (hlt : ∀ i, q < ℓ i) : Nat.Coprime (∏ i, ℓ i) q := by
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).mpr fun hd => ?_)
  obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  have := (Nat.prime_dvd_prime_iff_eq hq (mem_allowed_prime (hℓ i))).mp hi
  exact (hlt i).ne this

/-- **Buchstab step for marked counts.** -/
theorem markCount_buchstab {r : ℕ} {N : ℕ} (hN : 1 < N) {K : Set (Fin r → ℝ)}
    {z : (Fin r → ℝ) → ℝ} {ξ : ℝ} (hK : ∀ t ∈ K, ∀ i, z t ≤ t i)
    (hξ : ∀ t ∈ K, ξ ≤ z t) (n : ℕ) :
    markCount N K (fun _ => ξ) n =
      markCount N K z n + markCount N (derivedD K z ξ) lastCoord n := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have step : ∀ ℓ ∈ markTuples N K,
      (if (∏ i, ℓ i) ∣ n ∧ Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ ξ) n
        then (1 : ℝ) else 0) =
      (if (∏ i, ℓ i) ∣ n ∧
          Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ z (expVec N ℓ)) n
        then (1 : ℝ) else 0) +
        ∑ q ∈ Buchstab.interval (allowedPrimes N) ((N : ℝ) ^ ξ) ((N : ℝ) ^ z (expVec N ℓ)),
          (if (∏ i, ℓ i) ∣ n ∧ q ∣ n ∧ Buchstab.survives (allowedPrimes N) q n
            then (1 : ℝ) else 0) := by
    intro ℓ hℓ
    exact ite_buchstab (Real.rpow_le_rpow_of_exponent_le hN1
      (hξ _ (mem_markTuples.mp hℓ).2.2)) _ _
  unfold markCount
  rw [Finset.sum_congr rfl step, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => (Fin.snoc x.1 x.2 : Fin (r + 1) → ℕ))
    (fun ℓ' => ⟨Fin.init ℓ', ℓ' (Fin.last r)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨ℓ, q⟩ hx
    obtain ⟨hℓ, hq⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hqA, hqw, hqz⟩ := Finset.mem_filter.mp hq
    obtain ⟨ha, hs, hD⟩ := mem_markTuples.mp hℓ
    have hq0 := mem_allowed_pos hqA
    refine mem_markTuples.mpr ⟨fun i => ?_, ?_, ?_⟩
    · induction i using Fin.lastCases with
      | last => simpa using hqA
      | cast i => simpa using ha i
    · exact (strictAnti_snoc_iff _ _).mpr
        ⟨hs, fun i => by exact_mod_cast hqz.trans_le (rpow_le_mark hN hK hℓ i)⟩
    · rw [expVec_snoc]
      refine ⟨by simpa using hD, ?_, ?_⟩
      · simpa using (le_rpow_iff_logDiv hN hq0 ξ).mp hqw
      · simpa using (lt_rpow_iff_logDiv hN hq0 _).mp hqz
  · intro ℓ' hℓ'
    obtain ⟨ha, hs, hD⟩ := mem_markTuples.mp hℓ'
    have hsnoc : (Fin.snoc (Fin.init ℓ') (ℓ' (Fin.last r)) : Fin (r + 1) → ℕ) = ℓ' :=
      Fin.snoc_init_self ℓ'
    have hs' := (strictAnti_snoc_iff (Fin.init ℓ') (ℓ' (Fin.last r))).mp (by rw [hsnoc]; exact hs)
    have hexp : expVec N ℓ' = Fin.snoc (expVec N (Fin.init ℓ'))
        (Real.log (ℓ' (Fin.last r)) / Real.log N) := by
      conv_lhs => rw [← hsnoc]
      exact expVec_snoc N _ _
    rw [hexp] at hD
    obtain ⟨hD1, hD2, hD3⟩ := hD
    simp only [Fin.init_snoc, Fin.snoc_last] at hD1 hD2 hD3
    have hq0 := mem_allowed_pos (ha (Fin.last r))
    refine Finset.mem_sigma.mpr ⟨mem_markTuples.mpr ⟨fun i => ha _, hs'.1, hD1⟩, ?_⟩
    refine Finset.mem_filter.mpr ⟨ha _, (le_rpow_iff_logDiv hN hq0 ξ).mpr hD2,
      (lt_rpow_iff_logDiv hN hq0 _).mpr hD3⟩
  · rintro ⟨ℓ, q⟩ _
    simp
  · intro ℓ' _
    simp
  · rintro ⟨ℓ, q⟩ hx
    obtain ⟨hℓ, hq⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hqA, -, hqz⟩ := Finset.mem_filter.mp hq
    have hq0 := mem_allowed_pos hqA
    have hlt : ∀ i, q < ℓ i := fun i => by
      exact_mod_cast hqz.trans_le (rpow_le_mark hN hK hℓ i)
    have hcop := coprime_of_lt_marks (mem_markTuples.mp hℓ).1 (mem_allowed_prime hqA) hlt
    have hprod : (∏ i, (Fin.snoc ℓ q : Fin (r + 1) → ℕ) i) = (∏ i, ℓ i) * q := by
      rw [Fin.prod_univ_castSucc]; simp
    have hcut : (N : ℝ) ^ lastCoord (expVec N (Fin.snoc ℓ q : Fin (r + 1) → ℕ)) = q := by
      simp only [lastCoord, expVec_snoc, Fin.snoc_last]
      exact rpow_logDiv hN hq0
    simp only [hprod, hcut]
    have hiff : (∏ i, ℓ i) * q ∣ n ↔ (∏ i, ℓ i) ∣ n ∧ q ∣ n :=
      ⟨fun h => ⟨(Nat.dvd_mul_right _ _).trans h, (Nat.dvd_mul_left _ _).trans h⟩,
        fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    simp only [hiff, and_assoc]

end Goldbach1745928.V7.Transfer
