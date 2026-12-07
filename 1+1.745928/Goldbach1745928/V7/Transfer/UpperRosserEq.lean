import Goldbach1745928.V7.Transfer.UpperSub
import MathlibNt.SieveTheory.LinearSieve.UpperRosserDensity

/-!
# Upper certificate (A): the Rosser upper main sum as a projected cubic mass

`mainSum_upperRosserWeight_eq_admittedMass`: for a bounding sieve `S` and a natural level
`D > 1`, `S.mainSum (upperRosserWeight S.prodPrimes D)` equals
`admittedMass (cubicAccept D 1) S.nu [] (primes of S sorted decreasingly)`.
This links riv's Rosser–Iwaniec upper bound with `Projection.cubic_projection`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.Projection MathlibNt.SieveTheory MathlibNt.SieveTheory.LinearSieve

theorem sum_sublists'_toFinset (l : List ℕ) (hl : l.Nodup) (f : Finset ℕ → ℝ) :
    (l.sublists'.map fun s => f s.toFinset).sum = ∑ t ∈ l.toFinset.powerset, f t := by
  induction l generalizing f with
  | nil => simp
  | cons p ps ih =>
    have hp : p ∉ ps := (List.nodup_cons.mp hl).1
    have hp' : p ∉ ps.toFinset := by simpa using hp
    have ih' := ih (List.nodup_cons.mp hl).2
    rw [List.sublists'_cons, List.map_append, List.sum_append, List.map_map, List.toFinset_cons,
      Finset.sum_powerset_insert hp', ih' f, ← ih' (fun t => f (insert p t))]
    simp [Function.comp_def]

theorem take_succ_eq {s : List ℕ} {j : ℕ} (hj : j < s.length) :
    s.take (j + 1) = s.take j ++ [s[j]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl

theorem cubicAccept_take_iff {D : ℝ} {s : List ℕ} {i : ℕ} (hi : i ≤ s.length) :
    cubicAccept D 1 (s.take i) = true ↔
      ∀ j (hj : j < s.length), i = j + 1 → Even j →
        (((s.take j).prod * s[j] ^ 3 : ℕ) : ℝ) < D := by
  unfold cubicAccept
  constructor
  · intro h j hj hij hev
    subst hij
    have hne : s.take (j + 1) ≠ [] := by
      intro h0; have := congrArg List.length h0; rw [List.length_take, List.length_nil] at this; omega
    have hlen : (s.take (j + 1)).length % 2 = 1 := by
      rw [List.length_take, min_eq_left hi]; obtain ⟨m, rfl⟩ := hev; omega
    rw [if_pos ⟨hne, hlen⟩, decide_eq_true_iff, take_succ_eq hj] at h
    simp only [List.prod_append, List.prod_singleton, List.getLastD_concat] at h
    push_cast at h ⊢
    linarith [show ((s.take j).prod : ℝ) * s[j] * (s[j] : ℝ) ^ 2 =
      ((s.take j).prod : ℝ) * (s[j] : ℝ) ^ 3 by ring]
  · intro h
    split_ifs with hc
    · obtain ⟨hne, hlen⟩ := hc
      rw [List.length_take, min_eq_left hi] at hlen
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      have hj : j < s.length := by omega
      have := h j hj rfl (by rw [Nat.even_iff]; omega)
      rw [decide_eq_true_iff, take_succ_eq hj]
      simp only [List.prod_append, List.prod_singleton, List.getLastD_concat]
      push_cast at this ⊢
      linarith [show ((s.take j).prod : ℝ) * s[j] * (s[j] : ℝ) ^ 2 =
        ((s.take j).prod : ℝ) * (s[j] : ℝ) ^ 3 by ring]
    · rfl

theorem allPref_iff_cubes {D : ℝ} {s : List ℕ} :
    AllPref (cubicAccept D 1) [] s ↔
      ∀ j (hj : j < s.length), Even j → (((s.take j).prod * s[j] ^ 3 : ℕ) : ℝ) < D := by
  unfold AllPref
  simp only [List.nil_append]
  constructor
  · intro h j hj hev
    exact (cubicAccept_take_iff (by omega)).mp (h (j + 1) (by omega)) j hj rfl hev
  · intro h i hi
    exact (cubicAccept_take_iff hi).mpr fun j hj _ hev => h j hj hev

theorem prod_le_cube_of_pairwise {s : List ℕ} (hpw : s.Pairwise (· > ·)) (hpos : ∀ p ∈ s, 1 ≤ p)
    (hne : s ≠ []) : ∃ j, ∃ hj : j < s.length, Even j ∧ s.prod ≤ (s.take j).prod * s[j] ^ 3 := by
  have hn : 0 < s.length := List.length_pos_iff.mpr hne
  have hge : ∀ i (hi : i < s.length), 1 ≤ s[i] := fun i hi => hpos _ (List.getElem_mem hi)
  have hsplit : ∀ j (hj : j < s.length),
      s.prod = (s.take j).prod * s[j] * (s.drop (j + 1)).prod := by
    intro j hj
    rw [← List.prod_singleton (x := s[j]), ← List.prod_append, ← take_succ_eq hj,
      ← List.prod_append, List.take_append_drop]
  rcases Nat.even_or_odd s.length with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hj : 2 * m - 2 < s.length := by omega
    have hj1 : 2 * m - 2 + 1 < s.length := by omega
    refine ⟨2 * m - 2, hj, ⟨m - 1, by omega⟩, ?_⟩
    rw [hsplit _ hj, List.drop_eq_getElem_cons hj1,
      List.drop_eq_nil_of_le (show s.length ≤ 2 * m - 2 + 1 + 1 by omega)]
    have hlt : s[2 * m - 2] > s[2 * m - 2 + 1] :=
      List.pairwise_iff_getElem.mp hpw _ _ hj hj1 (by omega)
    have h1 := hge _ hj
    simp only [List.prod_cons, List.prod_nil, mul_one]
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ ?_
    calc s[2 * m - 2] * s[2 * m - 2 + 1] ≤ s[2 * m - 2] * s[2 * m - 2] :=
          Nat.mul_le_mul_left _ hlt.le
      _ ≤ s[2 * m - 2] ^ 3 := by
          rw [show s[2 * m - 2] ^ 3 = s[2 * m - 2] * s[2 * m - 2] * s[2 * m - 2] by ring]
          exact Nat.le_mul_of_pos_right _ (by omega)
  · have hj : 2 * m < s.length := by omega
    refine ⟨2 * m, hj, even_two_mul m, ?_⟩
    rw [hsplit _ hj, List.drop_eq_nil_of_le (show s.length ≤ 2 * m + 1 by omega)]
    simp only [List.prod_nil, mul_one]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)

/-- For a strictly decreasing list of positive integers, the cube prefix tests and the
Rosser upper set conditions coincide. -/
theorem allPref_iff_rosser {D : ℕ} (hD : 1 < D) {s : List ℕ} (hpw : s.Pairwise (· > ·))
    (hpos : ∀ p ∈ s, 1 ≤ p) :
    AllPref (cubicAccept (D : ℝ) 1) [] s ↔
      s.toFinset.prod id < D ∧ UpperRosserAdmissibleSet D s.toFinset := by
  have hnd : s.Nodup := hpw.imp fun h => h.ne'
  have hsort : s.toFinset.sort (· ≥ ·) = s := (List.toFinset_sort (· ≥ ·) hnd).mpr (hpw.imp fun h => h.le)
  rw [upperRosserAdmissibleSet_iff_sorted_prefix_cube_lt, hsort, allPref_iff_cubes,
    List.prod_toFinset id hnd, List.map_id]
  simp only [Nat.cast_lt]
  constructor
  · intro h
    refine ⟨?_, h⟩
    by_cases hne : s = []
    · subst hne; simpa using hD
    · obtain ⟨j, hj, hev, hle⟩ := prod_le_cube_of_pairwise hpw hpos hne
      exact lt_of_le_of_lt hle (h j hj hev)
  · exact fun h => h.2

theorem subTerm_eq_setWeight {D : ℕ} (hD : 1 < D) (ν : ℕ → ℝ) {s : List ℕ}
    (hpw : s.Pairwise (· > ·)) (hpos : ∀ p ∈ s, 1 ≤ p) :
    subTerm (cubicAccept (D : ℝ) 1) ν [] s =
      upperRosserSetWeight D s.toFinset * ∏ p ∈ s.toFinset, ν p := by
  have hnd : s.Nodup := hpw.imp fun h => h.ne'
  unfold subTerm upperRosserSetWeight
  rw [List.prod_toFinset ν hnd, List.toFinset_card_of_nodup hnd]
  by_cases h : AllPref (cubicAccept (D : ℝ) 1) [] s
  · have h' := (allPref_iff_rosser hD hpw hpos).mp h
    rw [if_pos h, if_pos h']
    rcases Nat.even_or_odd s.length with he | ho
    · rw [if_pos he, he.neg_one_pow]
    · rw [if_neg (Nat.not_even_iff_odd.mpr ho), ho.neg_one_pow]
  · rw [if_neg h, if_neg (fun h' => h ((allPref_iff_rosser hD hpw hpos).mpr h')), zero_mul]

/-- **Rosser upper main sum = projected cubic mass.** -/
theorem mainSum_upperRosserWeight_eq_admittedMass (S : BoundingSieve) {D : ℕ} (hD : 1 < D) :
    S.mainSum (upperRosserWeight S.prodPrimes D) =
      admittedMass (cubicAccept (D : ℝ) 1) S.nu [] (S.prodPrimes.primeFactors.sort (· ≥ ·)) := by
  set l := S.prodPrimes.primeFactors.sort (· ≥ ·)
  have hnd : l.Nodup := Finset.sort_nodup _ _
  have hpw : l.Pairwise (· > ·) := (Finset.sortedGT_sort _).pairwise
  rw [mainSum_upperRosserWeight_eq_setDensitySum, upperRosserSetDensitySum,
    admittedMass_eq_sum_sublists]
  conv_lhs => rw [← Finset.sort_toFinset S.prodPrimes.primeFactors (· ≥ ·)]
  rw [← sum_sublists'_toFinset l hnd]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  have hsub := List.mem_sublists'.mp hs
  refine (subTerm_eq_setWeight hD _ (hpw.sublist hsub) fun p hp => ?_).symm
  have : p ∈ S.prodPrimes.primeFactors := (Finset.mem_sort _).mp (hsub.subset hp)
  exact (Nat.prime_of_mem_primeFactors this).one_lt.le

end Goldbach1745928.V7.Transfer
