import Goldbach1745928.V7.Upper.BoxBuchstab2

/-! # Helpers for `siftCount_expand`: the Buchstab counts as marked sifted counts -/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Upper

open Transfer Buchstab

variable {k : ℕ} (N : ℕ) (b : Box k)

/-- The remainder map of a box. -/
def remV (N : ℕ) {k : ℕ} (p : Fin k → ℕ) : ℕ := N - ∏ j, p j

/-- Tuples of the box whose remainder is divisible by every mark `ℓ i` and survives below `Z`. -/
noncomputable def gm {r : ℕ} (ℓ : Fin r → ℕ) (Z : ℝ) : ℝ :=
  ∑ x ∈ b.tuples.filter (fun x => ∀ i, ℓ i ∣ remV N x),
    if survives (allowedPrimes N) Z (remV N x) then (1 : ℝ) else 0

theorem signedCount_cast (s : Finset (Fin k → ℕ)) (Z : ℝ) :
    ((signedCount s (remV N) (allowedPrimes N) Z : ℤ) : ℝ) =
      ∑ x ∈ s, if survives (allowedPrimes N) Z (remV N x) then (1 : ℝ) else 0 := by
  unfold signedCount count sifted
  push_cast
  refine sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

theorem markedSifted_eq {r : ℕ} (D : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ) :
    markedSifted N b D z = ∑ ℓ ∈ markTuples N D, gm N b ℓ ((N : ℝ) ^ z (expVec N ℓ)) := by
  unfold markedSifted gm
  refine sum_congr rfl fun ℓ hℓ => ?_
  obtain ⟨hℓP, hanti, -⟩ := mem_filter.mp hℓ
  have hP : ∀ i, (ℓ i).Prime := fun i => allowed_prime (Fintype.mem_piFinset.mp hℓP i)
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have := prod_dvd_iff_of_primes hP hanti.injective (N - ∏ j, x j)
  unfold remV
  by_cases h1 : ∏ i, ℓ i ∣ N - ∏ j, x j
  · have h2 := this.mp h1
    simp [h1, h2]
  · have h2 : ¬ ∀ i, ℓ i ∣ N - ∏ j, x j := fun h => h1 (this.mpr h)
    simp [h1, h2]

theorem gm0 (Z : ℝ) :
    gm N b (Fin.elim0 : Fin 0 → ℕ) Z = (signedCount b.tuples (remV N) (allowedPrimes N) Z : ℝ) := by
  rw [signedCount_cast]; unfold gm; simp

theorem gm1 (p : ℕ) (Z : ℝ) :
    gm N b ![p] Z = (signedCount (mark b.tuples (remV N) p) (remV N) (allowedPrimes N) Z : ℝ) := by
  rw [signedCount_cast]; unfold gm mark; simp

theorem gm2 (p q : ℕ) (Z : ℝ) :
    gm N b ![p, q] Z = (signedCount (mark (mark b.tuples (remV N) p) (remV N) q) (remV N)
      (allowedPrimes N) Z : ℝ) := by
  rw [signedCount_cast]; unfold gm mark; simp [Fin.forall_fin_two, filter_filter]

theorem gm3 (p q r : ℕ) (Z : ℝ) :
    gm N b ![p, q, r] Z = (signedCount (mark (mark (mark b.tuples (remV N) p) (remV N) q)
      (remV N) r) (remV N) (allowedPrimes N) Z : ℝ) := by
  rw [signedCount_cast]; unfold gm mark
  simp [Fin.forall_fin_succ, filter_filter, and_assoc]

theorem gm4 (p q r s : ℕ) (Z : ℝ) :
    gm N b ![p, q, r, s] Z = (signedCount (mark (mark (mark (mark b.tuples (remV N) p)
      (remV N) q) (remV N) r) (remV N) s) (remV N) (allowedPrimes N) Z : ℝ) := by
  rw [signedCount_cast]; unfold gm mark
  simp [Fin.forall_fin_succ, filter_filter, and_assoc]

/-! ## The six terms -/

local notation "Sc" => fun (s : Finset (Fin k → ℕ)) (Z : ℝ) =>
  ((signedCount s (remV N) (allowedPrimes N) Z : ℤ) : ℝ)

variable {N} (hN : 2 ≤ N) (h ρ' ε : ℝ)
include hN

omit hN in
theorem root_eq : markedSifted N b (rootTerm h).D (rootTerm h).z =
    Sc b.tuples ((N : ℝ) ^ h) := by
  show markedSifted N b Set.univ (fun _ => h) = _
  rw [markedSifted_eq, markTuples_rank0, sum_singleton, gm0]

theorem one_eq : markedSifted N b (oneTerm h ρ').D (oneTerm h ρ').z =
    ∑ p ∈ interval (allowedPrimes N) ((N : ℝ) ^ h) ((N : ℝ) ^ ρ'),
      Sc (mark b.tuples (remV N) p) ((N : ℝ) ^ h) := by
  show markedSifted N b {t | h ≤ t 0 ∧ t 0 < ρ'} (fun _ => h) = _
  rw [markedSifted_eq, ← sum_rank1 hN]
  simp only [gm1]

theorem two_eq : markedSifted N b (twoTerm h ρ').D (twoTerm h ρ').z =
    ∑ p ∈ interval (allowedPrimes N) ((N : ℝ) ^ h) ((N : ℝ) ^ ρ'),
      ∑ q ∈ interval (allowedPrimes N) ((N : ℝ) ^ h) (p : ℝ),
        Sc (mark (mark b.tuples (remV N) p) (remV N) q) ((N : ℝ) ^ h) := by
  show markedSifted N b {t | h ≤ t 1 ∧ t 1 < t 0 ∧ t 0 < ρ'} (fun _ => h) = _
  rw [markedSifted_eq, ← sum_rank2 hN]
  simp only [gm2]

theorem threeA_eq : markedSifted N b (threeATerm h ρ' ε).D (threeATerm h ρ' ε).z =
    ∑ p ∈ interval (allowedPrimes N) ((N : ℝ) ^ h) ((N : ℝ) ^ ρ'),
      ∑ q ∈ interval (allowedPrimes N) ((N : ℝ) ^ h) (p : ℝ),
        ∑ r ∈ interval (allowedPrimes N) ((N : ℝ) ^ h) (q : ℝ),
          if expVec N ![p, q, r] ∈ expandSet ε then 0 else
            Sc (mark (mark (mark b.tuples (remV N) p) (remV N) q) (remV N) r) (r : ℝ) := by
  show markedSifted N b (threeD h ρ' \ expandSet ε) (fun t => t 2) = _
  rw [markedSifted_eq, markTuples_diff, sum_filter]
  erw [← sum_rank3 hN h ρ']
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r hr => ?_
  have hr0 : 0 < r := allowed_pos (mem_filter.mp hr).1
  have e2 : expVec N ![p, q, r] 2 = Real.log r / Real.log N := rfl
  rw [e2, rpow_expVec hN hr0, gm3]
  split_ifs <;> rfl

theorem threeB_eq : markedSifted N b (threeBTerm h ρ' ε).D (threeBTerm h ρ' ε).z =
    ∑ p ∈ interval (allowedPrimes N) ((N : ℝ) ^ h) ((N : ℝ) ^ ρ'),
      ∑ q ∈ interval (allowedPrimes N) ((N : ℝ) ^ h) (p : ℝ),
        ∑ r ∈ interval (allowedPrimes N) ((N : ℝ) ^ h) (q : ℝ),
          if expVec N ![p, q, r] ∈ expandSet ε then
            Sc (mark (mark (mark b.tuples (remV N) p) (remV N) q) (remV N) r) ((N : ℝ) ^ h)
          else 0 := by
  show markedSifted N b (threeD h ρ' ∩ expandSet ε) (fun _ => h) = _
  rw [markedSifted_eq, markTuples_inter, sum_filter]
  erw [← sum_rank3 hN h ρ']
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  rw [gm3]

omit hN in
theorem fourD_eq : fourD h ρ' ε =
    {t : Fin 4 → ℝ | h ≤ t 3 ∧ t 3 < t 2 ∧ t 2 < t 1 ∧ t 1 < t 0 ∧ t 0 < ρ'} ∩
      {t | init3 t ∈ expandSet ε} := by
  ext t
  simp only [fourD, threeD, Set.mem_inter_iff, Set.mem_ofPred_eq]
  have e0 : init3 t 0 = t 0 := rfl
  have e1 : init3 t 1 = t 1 := rfl
  have e2 : init3 t 2 = t 2 := rfl
  rw [e0, e1, e2]
  constructor
  · rintro ⟨⟨⟨-, h2, h3, h4⟩, hE⟩, h5, h6⟩; exact ⟨⟨h5, h6, h2, h3, h4⟩, hE⟩
  · rintro ⟨⟨h5, h6, h2, h3, h4⟩, hE⟩; exact ⟨⟨⟨by linarith, h2, h3, h4⟩, hE⟩, h5, h6⟩

theorem four_eq (g : FourthMark) (bs : List FourthBox) :
    markedSifted N b (fourTerm g bs h ρ' ε).D (fourTerm g bs h ρ' ε).z =
    ∑ p ∈ interval (allowedPrimes N) ((N : ℝ) ^ h) ((N : ℝ) ^ ρ'),
      ∑ q ∈ interval (allowedPrimes N) ((N : ℝ) ^ h) (p : ℝ),
        ∑ r ∈ interval (allowedPrimes N) ((N : ℝ) ^ h) (q : ℝ),
          if expVec N ![p, q, r] ∈ expandSet ε then
            ∑ s ∈ interval (allowedPrimes N) ((N : ℝ) ^ h) (r : ℝ),
              Sc (mark (mark (mark (mark b.tuples (remV N) p) (remV N) q) (remV N) r) (remV N) s)
                (s : ℝ)
          else 0 := by
  show markedSifted N b (fourD h ρ' ε) (fun t => t 3) = _
  rw [fourD_eq, markedSifted_eq, markTuples_inter, sum_filter, ← sum_rank4 hN]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  by_cases hE : expVec N ![p, q, r] ∈ expandSet ε
  · rw [if_pos hE]
    refine sum_congr rfl fun s hs => ?_
    have ei : init3 (expVec N ![p, q, r, s]) = expVec N ![p, q, r] := by
      funext i; fin_cases i <;> rfl
    have hs0 : 0 < s := allowed_pos (mem_filter.mp hs).1
    have e3 : expVec N ![p, q, r, s] 3 = Real.log s / Real.log N := rfl
    simp only [Set.mem_ofPred_eq, ei, if_pos hE]
    rw [e3, rpow_expVec hN hs0, gm4]
  · rw [if_neg hE]
    refine sum_eq_zero fun s _ => ?_
    have ei : init3 (expVec N ![p, q, r, s]) = expVec N ![p, q, r] := by
      funext i; fin_cases i <;> rfl
    simp only [Set.mem_ofPred_eq, ei, if_neg hE]

end Goldbach1745928.V7.Upper
