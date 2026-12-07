import Goldbach1745928.V7.Upper.BoxBuchstab1
import Goldbach1745928.V7.Upper.BoxBuchstab3

/-!
# V7 §4: from prime remainders to the exact four-mark Buchstab expansion

* `primeCount_le_sift`: a prime remainder `N - ∏p ≥ N^{ρ'}` survives sifting by
  `𝒫_N` below `N^{ρ'}`; the remainders below `N^{ρ'}` are counted separately.
* `smallCount_sum_le`: those small remainders contribute `o(H_N)` over
  polylogarithmic families of boxes.
* `siftCount_expand`: the exact Buchstab expansion
  `S(ρ') = root(h) - one(h) + two(h) - (threeA(t₃) + threeB(h) - four(t₄))`
  in terms of `Transfer.markedSifted`.
-/

open Finset MeasureTheory Set
open scoped Classical

namespace Goldbach1745928.V7.Upper

open Transfer

/-- Tuples of the box whose remainder survives sifting below `z`. -/
noncomputable def siftCount {k : ℕ} (N : ℕ) (b : Box k) (z : ℝ) : ℝ :=
  ∑ p ∈ b.tuples, if Buchstab.survives (allowedPrimes N) z (N - ∏ j, p j) then (1 : ℝ) else 0

/-- Tuples of the box whose remainder `N - ∏p` is below `z`. -/
noncomputable def smallCount {k : ℕ} (N : ℕ) (b : Box k) (z : ℝ) : ℝ :=
  ∑ p ∈ b.tuples, if ((N - ∏ j, p j : ℕ) : ℝ) < z then (1 : ℝ) else 0

theorem primeCount_le_sift {k : ℕ} (N : ℕ) (b : Box k) (z : ℝ) :
    primeCount N b ≤ siftCount N b z + smallCount N b z := by
  unfold primeCount siftCount smallCount
  rw [← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  set n := N - ∏ j, p j
  by_cases hn : n.Prime
  · by_cases hz : (n : ℝ) < z
    · simp only [hn, hz, if_true]; split_ifs <;> norm_num
    · have hs : Buchstab.survives (allowedPrimes N) z n := by
        intro q hq hqz hqn
        have hqp : q.Prime := (mem_filter.mp hq).2.1
        have : q = n := (Nat.prime_dvd_prime_iff_eq hqp hn).mp hqn
        subst this; exact hz hqz
      simp [hn, hs, hz]
  · simp only [hn, if_false]; split_ifs <;> norm_num

theorem smallCount_sum_le {κ B ρ' : ℝ} (hρ' : ρ' < 1) {k : ℕ} (hk : k ≤ 11) (C η : ℝ)
    (hη : 0 < η) : ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ bs : List (Box k), (bs.length : ℝ) ≤ Real.log N ^ C →
      (∀ b ∈ bs, b.Admissible κ B N) →
      (bs.map fun b => smallCount N b ((N : ℝ) ^ ρ')).sum ≤ η * H N := by
  have hu := universalFactor_pos
  obtain ⟨N₀, hN₀⟩ := small_asymp hρ' C ((11 ^ 11 : ℕ) : ℝ) (η * universalFactor)
    (by positivity) (by positivity)
  refine ⟨max N₀ 2, fun N hN bs hlen hadm => ?_⟩
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hz : 0 ≤ (N : ℝ) ^ ρ' := by positivity
  set M : ℝ := ((11 ^ 11 : ℕ) : ℝ) * ((N : ℝ) ^ ρ' + 1)
  have hb : ∀ b ∈ bs, smallCount N b ((N : ℝ) ^ ρ') ≤ M := by
    intro b hb
    obtain ⟨_, _, _, _, _, hprod⟩ := hadm b hb
    refine (small_card_le N b hprod hz).trans ?_
    have : k ^ k ≤ 11 ^ 11 := (Nat.pow_le_pow_left hk k).trans (Nat.pow_le_pow_right (by norm_num) hk)
    have : ((k ^ k : ℕ) : ℝ) ≤ ((11 ^ 11 : ℕ) : ℝ) := by exact_mod_cast this
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hsum := list_sum_map_le bs hb
  rw [List.map_const', List.sum_replicate, nsmul_eq_mul] at hsum
  have hM : 0 ≤ M := by positivity
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN2)
  have hA := hN₀ N ((le_max_left _ _).trans hN)
  have hsf := universalFactor_le_singularFactor N
  calc _ ≤ (bs.length : ℝ) * M := hsum
    _ ≤ Real.log N ^ C * M := mul_le_mul_of_nonneg_right hlen hM
    _ ≤ η * universalFactor * (N / Real.log N ^ 2) := by simpa [M, mul_assoc] using hA
    _ ≤ η * H N := by
      unfold H
      rw [mul_assoc, mul_div_assoc]
      gcongr

theorem siftCount_expand {h ρ' ε : ℝ} (hp : Params h ρ' ε) (g : FourthMark) (bs : List FourthBox)
    {N : ℕ} (hN : 2 ≤ N) {k : ℕ} (b : Box k) :
    siftCount N b ((N : ℝ) ^ ρ') =
      markedSifted N b (rootTerm h).D (rootTerm h).z -
      markedSifted N b (oneTerm h ρ').D (oneTerm h ρ').z +
      markedSifted N b (twoTerm h ρ').D (twoTerm h ρ').z -
      (markedSifted N b (threeATerm h ρ' ε).D (threeATerm h ρ' ε).z +
        markedSifted N b (threeBTerm h ρ' ε).D (threeBTerm h ρ' ε).z -
        markedSifted N b (fourTerm g bs h ρ' ε).D (fourTerm g bs h ρ' ε).z) := by
  obtain ⟨-, hh1, -, -, hρ1, -⟩ := hp
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hhρ : (N : ℝ) ^ h ≤ (N : ℝ) ^ ρ' := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hsift : siftCount N b ((N : ℝ) ^ ρ') =
      ((Buchstab.signedCount b.tuples (remV N) (allowedPrimes N) ((N : ℝ) ^ ρ') : ℤ) : ℝ) := by
    rw [signedCount_cast]; rfl
  have E := congrArg (Int.cast : ℤ → ℝ)
    (Buchstab.three_mark_expansion b.tuples (remV N) (primes := allowedPrimes N) hhρ)
  push_cast at E
  rw [hsift, E, root_eq, one_eq b hN, two_eq b hN, threeA_eq b hN, threeB_eq b hN,
    four_eq b hN]
  beta_reduce
  congr 1
  simp only [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r hr => ?_
  have hsplit := congrArg (Int.cast : ℤ → ℝ)
    (Buchstab.signed_split (Buchstab.mark (Buchstab.mark (Buchstab.mark b.tuples (remV N) p)
      (remV N) q) (remV N) r) (remV N) (primes := allowedPrimes N) (mem_filter.mp hr).2.1)
  push_cast at hsplit
  split_ifs
  · linarith
  · ring

end Goldbach1745928.V7.Upper
