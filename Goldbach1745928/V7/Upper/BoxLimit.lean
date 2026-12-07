import Goldbach1745928.V7.Upper.BoxLimit11
import Goldbach1745928.V7.Upper.BoxWalls

/-!
# V7 §4: the limit `h ↓ 0`, `ε ↓ 0`, `ρ' ↑ ρ` of the four-mark density

Comparison with the reference cap `Θ` through the identities (B)
(`SieveCalculus.scaled_profile_integral`), the decay of `F - f`, and the
tail bound of (U).
-/

open Finset MeasureTheory Set

namespace Goldbach1745928.V7.Upper

open Transfer

/-- `WallsHyp` from `BoxWalls.mem_expandSet_of_lt`. -/
theorem wallsHyp : WallsHyp := fun _ hT h1 h2 h3 h4 h5 =>
  mem_expandSet_of_lt hT (by simp [W3, h1, h2, h3, h4, h5])

theorem fourMarkDensity_limit {F f : ℝ → ℝ} (hF : SieveProfiles F f) {g : FourthMark}
    (hg : g.Valid) (hb : g.Boxed) {c : ℝ} (hc : UStar F f - G4Gain F g < c) :
    ∃ h ρ' ε : ℝ, Params h ρ' ε ∧ fourMarkDensity F f g h ρ' ε ≤ c :=
  fourMarkDensity_limit_of_walls wallsHyp hF hg hb hc

end Goldbach1745928.V7.Upper
