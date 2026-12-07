import Goldbach1745928.V7.Upper.BoxWalls

/-!
# V7 §4: the six marked terms of the four-mark expansion (definitions)

The terms of `fourMarkDensity` as `Transfer.MarkedTerm`s, with their wall sets,
and the hypotheses of `lem:marked-transfer` for each of them on boxes of rank
`2 ≤ k ≤ 11`.
-/

open Finset MeasureTheory Set

namespace Goldbach1745928.V7.Upper

open Transfer

/-! ## The terms -/

noncomputable def rootTerm (h : ℝ) : MarkedTerm 0 :=
  ⟨univ, fun _ => h, fun _ => 49 / 100, ∅⟩

noncomputable def oneTerm (h ρ' : ℝ) : MarkedTerm 1 :=
  ⟨oneD h ρ', fun _ => h, fun t => vCap (t 0), ∅⟩

noncomputable def twoTerm (h ρ' : ℝ) : MarkedTerm 2 :=
  ⟨twoD h ρ', fun _ => h, fun t => vCap (t 0), ∅⟩

noncomputable def threeATerm (h ρ' ε : ℝ) : MarkedTerm 3 :=
  ⟨threeD h ρ' \ expandSet ε, fun t => t 2, T3v, W3⟩

noncomputable def threeBTerm (h ρ' ε : ℝ) : MarkedTerm 3 :=
  ⟨threeD h ρ' ∩ expandSet ε, fun _ => h, T3v, W3⟩

noncomputable def fourTerm (g : FourthMark) (bs : List FourthBox) (h ρ' ε : ℝ) : MarkedTerm 4 :=
  ⟨fourD h ρ' ε, fun t => t 3, T4v g, W4 bs⟩

theorem fourMarkDensity_eq (F f : ℝ → ℝ) (g : FourthMark) (bs : List FourthBox) (h ρ' ε : ℝ) :
    fourMarkDensity F f g h ρ' ε =
      markedDensity F (rootTerm h).D (rootTerm h).z (rootTerm h).T -
      markedDensity f (oneTerm h ρ').D (oneTerm h ρ').z (oneTerm h ρ').T +
      markedDensity F (twoTerm h ρ').D (twoTerm h ρ').z (twoTerm h ρ').T -
      (markedDensity f (threeATerm h ρ' ε).D (threeATerm h ρ' ε).z (threeATerm h ρ' ε).T +
        markedDensity f (threeBTerm h ρ' ε).D (threeBTerm h ρ' ε).z (threeBTerm h ρ' ε).T -
        markedDensity F (fourTerm g bs h ρ' ε).D (fourTerm g bs h ρ' ε).z
          (fourTerm g bs h ρ' ε).T) := rfl

end Goldbach1745928.V7.Upper
