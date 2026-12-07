import Goldbach1745928.V7.Weight.BuchstabProfile
import Goldbach1745928.V7.Weight.BuchstabS12

/-!
# Terms of the exact root reduction (formula (B); eunha2)

`rootTreeDensity z = rootBase z + rootG1 z + rootG2 z + rootG3 z − rootStrip z`
(`BuchstabRootRed.rootTreeDensity_eq`). All terms are iterated integrals over real variables
`x = t₀ ∈ [h, z)`, `y = t₁ ∈ [h, x)`, `u = t₂ ∈ [h, y)`; `pos2` is `x + 3y + δ < level2 x y`.
Interface file: the certificate files (`BuchstabRootG1`, `BuchstabRootG2`, `BuchstabRootG3*`)
bound these definitions from below.
-/

namespace Goldbach1745928.V7.Weight

open MeasureTheory Set
open scoped Classical

/-- BV cap of the root. -/
noncomputable def rootT0 : ℝ := 49 / 100

/-- `4 𝒻(T₀/z)/z`. -/
noncomputable def rootBase (z : ℝ) : ℝ := 4 * pL (rootT0 / z) / z

/-- First-level gain integrand `[𝓕((T₀−t)/t) − 𝓕((L₁(t)−t)/t)]/t²`. -/
noncomputable def rootK1 (t : ℝ) : ℝ :=
  (pU ((rootT0 - t) / t) - pU ((level1 t - t) / t)) / t ^ 2

noncomputable def rootG1 (z : ℝ) : ℝ := 4 * ∫ t in Ico hRoot z, rootK1 t

/-- `pos2` test in real variables. -/
def rootPos2 (x y : ℝ) : Prop := x + 3 * y + δRoot < level2 x y

/-- Second-level gain integrand on `pos2`:
`[𝒻((L₂−x−y)/y) − 𝒻((L₁(x)−x−y)/y)]/(x y²)`. -/
noncomputable def rootK2 (x y : ℝ) : ℝ :=
  if rootPos2 x y then
    (pL ((level2 x y - x - y) / y) - pL ((level1 x - x - y) / y)) / (y * (x * y))
  else 0

noncomputable def rootG2 (z : ℝ) : ℝ := 4 * ∫ x in Ico hRoot z, ∫ y in Ico hRoot x, rootK2 x y

/-- Strip integrand off `pos2`: `𝒻((L₁(x)−x−y)/y)/(x y²)` (nonzero only on a `δ`-strip). -/
noncomputable def rootKS (x y : ℝ) : ℝ :=
  if rootPos2 x y then 0 else pL ((level1 x - x - y) / y) / (y * (x * y))

noncomputable def rootStrip (z : ℝ) : ℝ :=
  4 * ∫ x in Ico hRoot z, ∫ y in Ico hRoot x, rootKS x y

/-- Third-level gain integrand on `pos2`:
`[𝓕((L₂−x−y−u)/u) − 𝓕((L₃−x−y−u)/u)]/(x y u²)`. -/
noncomputable def rootK3 (x y u : ℝ) : ℝ :=
  if rootPos2 x y then
    (pU ((level2 x y - x - y - u) / u) - pU ((level3 x y u - x - y - u) / u)) /
      (u * (x * y * u))
  else 0

noncomputable def rootG3 (z : ℝ) : ℝ :=
  4 * ∫ x in Ico hRoot z, ∫ y in Ico hRoot x, ∫ u in Ico hRoot y, rootK3 x y u

end Goldbach1745928.V7.Weight
