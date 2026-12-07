import Goldbach1745928.V7.Weight.BuchstabPGCell

/-!
# The root third-level gain cell bound (computable part; eunha2)

Mirror of `scripts_eunha2/rgz.py` (`val2`). Same scheme as the pair gain (`BuchstabPGCell`)
with old cap `level2 x y` (upper affine `rgGP`) and new cap `level3 x y u` bounded below by
the `ψ₂₃` branch `v(y+u)` (`br = true`) or the `ψ₁₃` branch `v(x+u)` (`br = false`).
Parameters: `cP = cN` (an upper bound of `1/(s_new x y u²)`) and
`cM` multiplied by `1 + G(s_old,min − 1)`, from
`𝓕(s₀) − 𝓕(s₁) = (s₁−s₀)(1+G(s₀−1))/(s₀s₁) − (G(s₁−1) − G(s₀−1))/s₁`.
-/

namespace Goldbach1745928.V7.Weight

/-- Scaled pieces of `capW x x x` and `capW x y y`. -/
def wXXXZ : List AZ :=
  [(1317888000000, -8486400, 0, 0), (1276938000000, -10015200, 0, 0), (2136576000000, -53414400, 0, 0)]
def wXYYZ : List AZ :=
  [(1317888000000, 0, -8486400, 0), (1276938000000, 0, -10015200, 0), (2136576000000, 0, -53414400, 0)]

/-- Lower bound of `pgS · level2` on the cell. -/
def rgPlo (B : ZBox) : ℤ :=
  max (max (lminB B (vpZ 1 0 0)) (lminB B (vpZ 0 1 0)))
    (max (lminB B (vpZ 1 1 0)) (max (wloB B wXXXZ) (wloB B wXYYZ)))

/-- Upper pieces of the five terms of `level2` (and `1/2` for inactive `ψ`). -/
def rgGL (B : ZBox) : List AZ :=
  [amB B (vpZ 1 0 0), amB B wXXXZ, amB B (vpZ 0 1 0), amB B (vpZ 1 1 0), amB B wXYYZ, halfZ]

/-- Upper affine of `pgS · level2`. -/
def rgGP (B : ZBox) : AZ :=
  let G := rgGL B
  let g0 := argminZ (B.x0 + B.x1) (B.y0 + B.y1) (B.u0 + B.u1) (azSub 0 halfZ)
    (G.map fun g => azSub 0 g) |> azSub 0
  let k := lmaxZ (fun g => mxbZ (azSub g g0) B) 0 G
  (g0.1 + k, g0.2)

/-- Branch pieces: `v(y+u)` (`true`) or `v(x+u)` (`false`). -/
def rgA (br : Bool) : List AZ := if br then vpZ 0 1 1 else vpZ 1 0 1
/-- Activity test argument: `2x+y+u` (`true`) or `x+2y+u` (`false`). -/
def rgAct (br : Bool) : AZ := if br then act23Z else (0, 26707200, 53414400, 26707200)

/-- Lower affine of the branch cap. -/
def rgLB (br : Bool) (B : ZBox) : AZ :=
  let a0 := amB B (rgA br)
  let k := lmaxZ (fun a => -mnbZ (azSub a a0) B) 0 (rgA br)
  (a0.1 - k, a0.2)

def rgIntOk (br : Bool) (B : ZBox) (gP lB : AZ) : Bool :=
  decide (B.x1 ≤ 12400 ∧ B.y1 ≤ B.x0 ∧ 160 ≤ B.u0 ∧ B.u0 < B.u1 ∧ B.u1 ≤ B.y0 ∧ B.y0 < B.y1 ∧
    B.x0 < B.x1 ∧ 26707200 * (B.x1 + 3 * B.y1) < rgPlo B ∧
    0 ≤ mnbZ (azSub lB gP) B ∧ 0 ≤ mnbZ (pgQ0 lB) B ∧ 0 < mnbZ (azSub lB sXYUZ) B ∧
    0 < mxbZ (azSub gP sXYUZ) B ∧ gP.2.2.2 = 0) &&
  (rgA br).all (fun a => decide (0 < mnbZ (azSub a (rgAct br)) B))

/-- Lower bound of `s_old − 1` on the cell. -/
def rgSo (B : ZBox) (gP : AZ) : ℚ := (mnbZ (azSub gP sXYUZ) B : ℚ) / (26707200 * B.u1) - 1

def rgParams (B : ZBox) (gP lB : AZ) : PGQ :=
  let c := pgParams B gP lB
  { c with cM := rdnB (c.cM * (1 + gtLo (rgSo B gP))), cP := c.cN }

/-- All checks of a cell. -/
def rgOk (br : Bool) (B : ZBox) : Bool :=
  rgIntOk br B (rgGP B) (rgLB br B) && decide (0 ≤ gtLo (rgSo B (rgGP B))) &&
    (pgFinOk B (rgGP B) (rgLB br B) (rgParams B (rgGP B) (rgLB br B)) &&
      pgExtraOk B (rgGP B) (rgParams B (rgGP B) (rgLB br B)))

/-- The rounded cell value (meaningful when `rgOk`). -/
def rgRaw (br : Bool) (B : ZBox) : ℚ :=
  rdn12 ((B.x1 - B.x0) * (B.y1 - B.y0) * (B.u1 - B.u0) / 80000 ^ 3 *
    (rgParams B (rgGP B) (rgLB br B)).valq (B.u0 / 80000) (B.u1 / 80000) (B.y0 / 80000)
      (B.y1 / 80000) (B.x0 / 80000) (B.x1 / 80000) * 10 ^ 6) / 10 ^ 6

def rgVal1 (br : Bool) (B : ZBox) : ℚ := pgPick (rgOk br B) (rgRaw br B)

/-- The cell's contribution: the better branch. -/
def rgVal (B : ZBox) : ℚ := max (rgVal1 true B) (rgVal1 false B)

end Goldbach1745928.V7.Weight
