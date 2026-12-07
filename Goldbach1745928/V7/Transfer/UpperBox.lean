import Goldbach1745928.V7.Transfer.UpperExp
import Goldbach1745928.V7.Transfer.LowerFLBox

/-!
# Upper certificate (A): realizing the projected residual sum by boxes

For a nodup list `L` of primes and families of exponent boxes `Sp j` (even rank `j`, an
outer cover of the admitted sublists of length `j`) and `Sm j` (odd rank `j`, pairwise
disjoint boxes all of whose tuples are admitted sublists), the rough pointwise bound
`1[no p ∈ L divides n] ≤ ∑_{s admitted} (-1)^|s| 1[∏ s ∣ n]` becomes
`1[...] ≤ ∑_{j ≤ J} ± ∑_{B} #{ℓ ∈ B : ∏ ℓ ∣ n}` (`residual_box_pointwise`).
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.Projection

/-- `#{ℓ ∈ B : ∏ ℓ ∣ n}`. -/
noncomputable def resCount {j : ℕ} (N n : ℕ) (B : EBox j) : ℕ :=
  ((B.tuples N).filter fun ℓ => (∏ i, ℓ i) ∣ n).card

/-- The tuple of a list of length `j`. -/
def tup (j : ℕ) (s : List ℕ) : Fin j → ℕ := fun i => s.getD i 0

theorem ofFn_tup {j : ℕ} {s : List ℕ} (hs : s.length = j) : List.ofFn (tup j s) = s := by
  subst hs
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [tup, List.getElem?_eq_getElem h2]

theorem prod_tup {j : ℕ} {s : List ℕ} (hs : s.length = j) : ∏ i, tup j s i = s.prod := by
  rw [← List.prod_ofFn, ofFn_tup hs]

theorem list_prod_dvd_of_primes {s : List ℕ} (hnd : s.Nodup) (hp : ∀ p ∈ s, p.Prime) {n : ℕ}
    (h : ∀ p ∈ s, p ∣ n) : s.prod ∣ n := by
  rw [← List.map_id s, ← List.prod_toFinset id hnd]
  exact Finset.prod_primes_dvd n (fun p hps => Nat.prime_iff.mp (hp p (List.mem_toFinset.mp hps)))
    fun p hps => h p (List.mem_toFinset.mp hps)

/-- The admitted sublists of length `j` whose elements all divide `n`. -/
noncomputable def admSet (acc : List ℕ → Bool) (L : List ℕ) (n j : ℕ) : Finset (List ℕ) :=
  L.sublists'.toFinset.filter fun s => s.length = j ∧ AllPref acc [] s ∧ ∀ p ∈ s, p ∣ n

theorem sum_sublists_eq_admSet (acc : List ℕ → Bool) {L : List ℕ} (hL : L.Nodup) (n J : ℕ)
    (hJ : ∀ s ∈ L.sublists', AllPref acc [] s → s.length ≤ J) :
    (L.sublists'.map fun s => if AllPref acc [] s ∧ ∀ p ∈ s, p ∣ n then
        ((-1 : ℝ) ^ s.length) else 0).sum =
      ∑ j ∈ range (J + 1), (-1 : ℝ) ^ j * ((admSet acc L n j).card : ℝ) := by
  rw [← List.sum_toFinset _ (List.nodup_sublists'.mpr hL)]
  simp only [admSet, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsub := List.mem_sublists'.mp (List.mem_toFinset.mp hs)
  by_cases h : AllPref acc [] s ∧ ∀ p ∈ s, p ∣ n
  · rw [if_pos h]
    have hlen := hJ s (List.mem_toFinset.mp hs) h.1
    rw [Finset.sum_eq_single s.length]
    · obtain ⟨h1, h2⟩ := h; simp [h1]; exact h2
    · intro b _ hb; simp [Ne.symm hb]
    · intro hb; exact absurd (Finset.mem_range.mpr (by omega)) hb
  · rw [if_neg h]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [if_neg (fun h' => h ⟨h'.2.1, h'.2.2⟩), Nat.cast_zero, mul_zero]

theorem prime_of_allowed {N p : ℕ} (h : p ∈ allowedPrimes N) : p.Prime :=
  (Finset.mem_filter.mp h).2.1

/-- **Residual box realization (pointwise).** -/
theorem residual_box_pointwise {N : ℕ} (D : ℝ) {L : List ℕ} (hL : L.Nodup)
    (hLp : ∀ p ∈ L, p ∈ allowedPrimes N) (n J : ℕ)
    (hJ : ∀ s ∈ L.sublists', AllPref (cubicAccept D 1) [] s → s.length ≤ J)
    (Sp Sm : (j : ℕ) → Finset (EBox j))
    (hplus : ∀ j, Even j → ∀ s ∈ L.sublists', s.length = j → AllPref (cubicAccept D 1) [] s →
      ∃ B ∈ Sp j, expVec N (tup j s) ∈ B.set)
    (hminus : ∀ j, ¬ Even j → ∀ B ∈ Sm j, ∀ ℓ ∈ B.tuples N,
      List.ofFn ℓ ∈ L.sublists' ∧ AllPref (cubicAccept D 1) [] (List.ofFn ℓ))
    (hdisj : ∀ j, ((Sm j : Set (EBox j))).PairwiseDisjoint EBox.set) :
    (if ∃ p ∈ L, p ∣ n then 0 else 1 : ℝ) ≤
      ∑ j ∈ range (J + 1), (if Even j then ∑ B ∈ Sp j, (resCount N n B : ℝ)
        else -∑ B ∈ Sm j, (resCount N n B : ℝ)) := by
  refine (rough_pointwise_upper D n L).trans ?_
  rw [sum_sublists_eq_admSet _ hL n J hJ]
  refine Finset.sum_le_sum fun j _ => ?_
  set T : EBox j → Finset (Fin j → ℕ) := fun B => (B.tuples N).filter fun ℓ => (∏ i, ℓ i) ∣ n
  by_cases hj : Even j
  · rw [if_pos hj, hj.neg_one_pow, one_mul]
    have hsub : admSet (cubicAccept D 1) L n j ⊆ ((Sp j).biUnion T).image List.ofFn := by
      intro s hs
      obtain ⟨hsL, hlen, hadm, hdvd⟩ := by simpa [admSet] using hs
      have hsL' : s ∈ L.sublists' := List.mem_sublists'.mpr hsL
      obtain ⟨B, hB, hex⟩ := hplus j hj s hsL' hlen hadm
      refine Finset.mem_image.mpr ⟨tup j s, Finset.mem_biUnion.mpr ⟨B, hB, ?_⟩, ofFn_tup hlen⟩
      have hmem : ∀ i, tup j s i ∈ allowedPrimes N := fun i => by
        have hi : (i : ℕ) < s.length := by omega
        have : tup j s i = s[(i : ℕ)] := by simp [tup, List.getElem?_eq_getElem hi]
        rw [this]; exact hLp _ (hsL.subset (List.getElem_mem hi))
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hmem, hex⟩, ?_⟩
      rw [prod_tup hlen]
      exact list_prod_dvd_of_primes (hL.sublist hsL)
        (fun p hp => prime_of_allowed (hLp p (hsL.subset hp))) hdvd
    calc ((admSet (cubicAccept D 1) L n j).card : ℝ) ≤ (((Sp j).biUnion T).image List.ofFn).card := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ((Sp j).biUnion T).card := by exact_mod_cast Finset.card_image_le
      _ ≤ ∑ B ∈ Sp j, (T B).card := by exact_mod_cast Finset.card_biUnion_le
      _ = ∑ B ∈ Sp j, (resCount N n B : ℝ) := by push_cast; rfl
  · rw [if_neg hj, (Nat.not_even_iff_odd.mp hj).neg_one_pow, neg_one_mul, neg_le_neg_iff]
    have hdT : ((Sm j : Set (EBox j))).PairwiseDisjoint T := by
      intro B hB B' hB' hne
      refine Finset.disjoint_left.mpr fun ℓ h h' => ?_
      have m1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
      have m2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h').1).2
      exact Set.disjoint_left.mp (hdisj j hB hB' hne) m1 m2
    have hsub : ((Sm j).biUnion T).image List.ofFn ⊆ admSet (cubicAccept D 1) L n j := by
      intro s hs
      obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨B, hB, hℓB⟩ := Finset.mem_biUnion.mp hℓ
      obtain ⟨hℓt, hdvd⟩ := Finset.mem_filter.mp hℓB
      obtain ⟨h1, h2⟩ := hminus j hj B hB ℓ hℓt
      refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr h1, List.length_ofFn, h2, fun p hp => ?_⟩
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact (Finset.dvd_prod_of_mem ℓ (Finset.mem_univ i)).trans hdvd
    calc ∑ B ∈ Sm j, (resCount N n B : ℝ) = ((Sm j).biUnion T).card := by
          rw [Finset.card_biUnion hdT]; push_cast; rfl
      _ = (((Sm j).biUnion T).image List.ofFn).card := by
          rw [Finset.card_image_of_injective _ List.ofFn_injective]
      _ ≤ (admSet (cubicAccept D 1) L n j).card := by exact_mod_cast Finset.card_le_card hsub

end Goldbach1745928.V7.Transfer
