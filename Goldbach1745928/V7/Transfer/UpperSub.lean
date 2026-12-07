import Goldbach1745928.Projection
import Mathlib.Data.List.Sublists
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# Upper certificate (A): sublist expansion of the projected Rosser mass

For an arbitrary prefix test `acc` (`Projection.admittedMass`), the admitted mass is the
signed sum over sublists all of whose prefixes are accepted:
`admittedMass acc g sel L = ∑_{s <+ L} [∀ i ≤ |s|, acc (sel ++ s.take i)] (-1)^|s| ∏ g`.

If `acc` rejects only at odd lengths (and is otherwise arbitrary), the admitted mass of
any `g ∈ [0,1]` dominates `∏ (1 - g)`; with `g = 1_T` this is the upper-sieve
inequality `1[L ∩ T = ∅] ≤ ∑_{s <+ L, s ⊆ T, admitted} (-1)^|s|`.
-/

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.Projection

/-- All prefixes `sel ++ s.take i`, `i ≤ |s|`, are accepted. -/
def AllPref (acc : List ℕ → Bool) (sel s : List ℕ) : Prop :=
  ∀ i, i ≤ s.length → acc (sel ++ s.take i) = true

theorem allPref_nil (acc : List ℕ → Bool) (sel : List ℕ) :
    AllPref acc sel [] ↔ acc sel = true := by
  constructor
  · intro h; simpa using h 0 (le_refl _)
  · intro h i hi; simp at hi; subst hi; simpa using h

theorem allPref_cons (acc : List ℕ → Bool) (sel : List ℕ) (p : ℕ) (s : List ℕ) :
    AllPref acc sel (p :: s) ↔ acc sel = true ∧ AllPref acc (sel ++ [p]) s := by
  constructor
  · intro h
    refine ⟨by simpa using h 0 (by simp), fun i hi => ?_⟩
    have := h (i + 1) (by simp; omega)
    simpa [List.take_succ_cons] using this
  · rintro ⟨h0, h⟩ i hi
    cases i with
    | zero => simpa using h0
    | succ i =>
      have := h i (by simp at hi; omega)
      simpa [List.take_succ_cons] using this

/-- The signed weight of a sublist. -/
noncomputable def subTerm (acc : List ℕ → Bool) (g : ℕ → ℝ) (sel s : List ℕ) : ℝ := by
  classical
  exact if AllPref acc sel s then (-1) ^ s.length * (s.map g).prod else 0

theorem admittedMass_eq_sum_sublists (acc : List ℕ → Bool) (g : ℕ → ℝ) (L sel : List ℕ) :
    admittedMass acc g sel L = (L.sublists'.map (subTerm acc g sel)).sum := by
  classical
  induction L generalizing sel with
  | nil =>
    simp only [admittedMass, List.sublists'_nil, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, subTerm, allPref_nil]
    by_cases h : acc sel = true <;> simp [h]
  | cons p ps ih =>
    rw [List.sublists'_cons, List.map_append, List.sum_append, List.map_map]
    have e2 : ∀ s, (subTerm acc g sel ∘ List.cons p) s =
        if acc sel = true then -(g p * subTerm acc g (sel ++ [p]) s) else 0 := by
      intro s
      simp only [Function.comp, subTerm, allPref_cons]
      by_cases h : acc sel = true
      · by_cases h' : AllPref acc (sel ++ [p]) s
        · simp [h, h', pow_succ]; ring
        · simp [h, h']
      · simp [h]
    by_cases h : acc sel = true
    · simp only [admittedMass, h, if_true, ih]
      rw [List.map_congr_left (fun s _ => e2 s)]
      simp only [h, if_true]
      have e4 : ∀ s, -(g p * subTerm acc g (sel ++ [p]) s) = (-g p) * subTerm acc g (sel ++ [p]) s :=
        fun s => by ring
      simp only [e4, List.sum_map_mul_left]
      ring
    · have e3 : ∀ s, subTerm acc g sel s = 0 := by
        intro s
        simp only [subTerm]
        rw [if_neg]
        intro hs
        cases s with
        | nil => exact h ((allPref_nil _ _).mp hs)
        | cons q t => exact h ((allPref_cons _ _ _ _).mp hs).1
      simp only [admittedMass, h, Bool.false_eq_true, if_false]
      rw [List.map_congr_left (fun s _ => e2 s), List.map_congr_left (fun s _ => e3 s)]
      simp [h]

theorem prod_map_divisibilityDensity (n : ℕ) (s : List ℕ) :
    (s.map (divisibilityDensity n)).prod = if ∀ p ∈ s, p ∣ n then 1 else 0 := by
  classical
  induction s with
  | nil => simp
  | cons q t ih =>
    rw [List.map_cons, List.prod_cons, ih]
    by_cases hq : q ∣ n <;> by_cases ht : ∀ p ∈ t, p ∣ n <;> simp [divisibilityDensity, hq, ht]

/-- **Rough pointwise upper bound** (V7 `lem:projection`, pointwise form): for any list of
choices, `1[no element divides n] ≤ ∑_{s <+ L admitted} (-1)^|s| 1[every element of s ∣ n]`. -/
theorem rough_pointwise_upper (D : ℝ) (n : ℕ) (L : List ℕ) :
    (if ∃ p ∈ L, p ∣ n then 0 else 1 : ℝ) ≤
      (L.sublists'.map fun s => by
        classical
        exact if AllPref (cubicAccept D 1) [] s ∧ ∀ p ∈ s, p ∣ n then
          ((-1 : ℝ) ^ s.length) else 0).sum := by
  classical
  have h := (cubic_pointwise_bounds D n L).2
  rw [admittedMass_eq_sum_sublists] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine List.map_congr_left fun s _ => ?_
  simp only [subTerm, prod_map_divisibilityDensity]
  by_cases h1 : AllPref (cubicAccept D 1) [] s <;> by_cases h2 : ∀ p ∈ s, p ∣ n <;> simp [h1, h2]

end Goldbach1745928.V7.Transfer
