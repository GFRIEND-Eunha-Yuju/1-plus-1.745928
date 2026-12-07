import Goldbach1745928.V7.Weight.BuchstabRGFinal
import Goldbach1745928.V7.Weight.BuchstabRGSum

/-!
# Third-level gain of the root tree for `S₂` (eunha2)

`rootG3 (31/200) ≥ 4 · rgTotal ≥ 0.0379`: strip certificates `BuchstabRGC*` (cells of
`BuchstabRGCell`), summed in `BuchstabRGSum`, integrated by `BuchstabRGChain`/`BuchstabRGFinal`.
-/

namespace Goldbach1745928.V7.Weight

open MeasureTheory

theorem rootG3_s2 : (379 / 10000 : ℝ) ≤ rootG3 (31 / 200) := by
  have h1 := rg_strips_le rgG rgRows rgRows_len
  have h2 : ((rgTotal : ℚ) : ℝ) ≤ ((∑ i ∈ Finset.range rgG.NX, rgStrip rgG i (rgRows i) : ℚ) : ℝ) := by
    exact_mod_cast rgSum
  have hX0 : pgXr rgG 0 = hRoot := by norm_num [pgXr, rgG, hRoot]
  have hXN : pgXr rgG rgG.NX = 31 / 200 := by norm_num [pgXr, rgG]
  have h3 := rootG3_ge_grid (z := 31 / 200) le_rfl (le_of_eq hX0.symm)
    (pgXr_mono rgG (Nat.zero_le _)) (le_of_eq hXN) (pgYr_mono rgG (Nat.zero_le rgG.NY))
    (pgUr_mono rgG (Nat.zero_le rgG.NU))
  have hT : (379 / 10000 : ℝ) ≤ 4 * ((rgTotal : ℚ) : ℝ) := by
    unfold rgTotal; push_cast; norm_num
  linarith
end Goldbach1745928.V7.Weight
