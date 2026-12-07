import Goldbach1745928.V7.Weight.BuchstabPGPieces
import Goldbach1745928.V7.Weight.BuchstabPGLevels

/-!
# The pair-gain cell bound (computable part; eunha2)

Mirror of `scripts_eunha2/pgz2.py`. Integer part (scaled, `AZ`/`ZBox`):
`gP ≥ pairCap` and `lB ≤ v(y+u)` (affine, on the cell), checks. Rational part: the cell value
`pgVal dm B` with `pgVal ≤ vol · (pgL3 B).val` (table bounds for `G`).
Branch: `ψ₂₃ = v(y+u)` of `level3`.
-/

namespace Goldbach1745928.V7.Weight

/-- Scaled `x + y + u`, `2x + y + u`, `1/2`. -/
def sXYUZ : AZ := (0, 26707200, 26707200, 26707200)
def act23Z : AZ := (0, 53414400, 26707200, 26707200)
def halfZ : AZ := (1068288000000, 0, 0, 0)

def lminB (B : ZBox) (l : List AZ) : ℤ := lminZ (fun a => mnbZ a B) (mnbZ (l.headD 0) B) l
def wloB (B : ZBox) (l : List AZ) : ℤ :=
  if l.all (fun a => decide (0 ≤ mnbZ (azSub a halfXZ) B)) then lminB B l else 0

def amB (B : ZBox) (l : List AZ) : AZ :=
  argminZ (B.x0 + B.x1) (B.y0 + B.y1) (B.u0 + B.u1) (l.headD 0) l

def pgPlo (B : ZBox) : ℤ :=
  max (max (lminB B (vpZ 1 0 0)) (lminB B (vpZ 1 1 0)))
    (max (max (wloB B wAZ) (wloB B wBZ)) 1068288000000)

/-- The upper pieces of the six terms of `pairCapRaw`. -/
def pgGL (B : ZBox) : List AZ :=
  [amB B (vpZ 1 0 0), amB B (vpZ 0 1 0), amB B (vpZ 1 1 0), amB B wAZ, amB B wBZ, halfZ]

def pgA : List AZ := vpZ 0 1 1

/-- Upper affine of `pairCap`: the largest piece at the center, shifted up. -/
def pgGP (B : ZBox) : AZ :=
  let G := pgGL B
  let g0 := argminZ (B.x0 + B.x1) (B.y0 + B.y1) (B.u0 + B.u1) (azSub 0 halfZ)
    (G.map fun g => azSub 0 g) |> azSub 0
  let k := lmaxZ (fun g => mxbZ (azSub g g0) B) 0 G
  (g0.1 + k, g0.2)

/-- Lower affine of `v(y+u)`: the least piece at the center, shifted down. -/
def pgLB (B : ZBox) : AZ :=
  let a0 := amB B pgA
  let k := lmaxZ (fun a => -mnbZ (azSub a a0) B) 0 pgA
  (a0.1 - k, a0.2)

/-- `lB(x,y,0) − x − y` (scaled). -/
def pgQ0 (lB : AZ) : AZ := (lB.1, lB.2.1 - 26707200, lB.2.2.1 - 26707200, 0)

/-- Domain `(a, b, c, d)` of `pairDomain`, scaled by `pgM`. -/
abbrev ZDom := ℤ × ℤ × ℤ × ℤ

def pgIntOk (dm : ZDom) (B : ZBox) (gP lB : AZ) : Bool :=
  decide (dm.1 ≤ B.x0 ∧ B.x1 ≤ dm.2.1 ∧ dm.2.2.1 ≤ B.y0 ∧ B.y1 ≤ dm.2.2.2 ∧ B.y1 ≤ B.x0 ∧
    160 ≤ B.u0 ∧ B.u0 < B.u1 ∧ B.u1 ≤ 7200 ∧ 0 < B.y0 ∧ B.y0 < B.y1 ∧ B.x0 < B.x1 ∧
    B.x1 ≤ 15625 ∧ 26707200 * (B.x1 + B.y1) + 384583680000 < pgPlo B ∧
    0 ≤ mnbZ (azSub lB gP) B ∧ 0 ≤ mnbZ (pgQ0 lB) B ∧ 0 < mnbZ (azSub lB sXYUZ) B ∧
    0 < mxbZ (azSub gP sXYUZ) B ∧ gP.2.2.2 = 0) &&
  pgA.all (fun a => decide (0 < mnbZ (azSub a act23Z) B))

/-! ## Rational part -/

/-- Lower bound of `G(t)` from the table (`t ≤ 4`). -/
def gtLo (t : ℚ) : ℚ :=
  if t ≤ 2 then 0 else
    let k := (⌊(t - 2) * 100⌋).toNat
    pgGlo k + (t - (2 + (k : ℚ) / 100)) * tabFLo k

/-- Upper bound of `G(t)` from the table (`t ≤ 4`). -/
def gtUp (t : ℚ) : ℚ :=
  if t ≤ 2 then 0 else
    let k := (⌊(t - 2) * 100⌋).toNat
    pgGup k + (t - (2 + (k : ℚ) / 100)) * tabFUp (k + 1)

/-- Rational cell parameters (same field meaning as `PGL`). -/
structure PGQ where
  n0 : ℚ
  nx : ℚ
  ny : ℚ
  nu : ℚ
  q0 : ℚ
  qx : ℚ
  qy : ℚ
  r0 : ℚ
  rx : ℚ
  ry : ℚ
  ρ : ℚ
  cM : ℚ
  cP : ℚ
  cN : ℚ

def rdnB (q : ℚ) : ℚ := (⌊q * 2 ^ 20⌋ : ℚ) / 2 ^ 20
def rupB (q : ℚ) : ℚ := (⌈q * 2 ^ 20⌉ : ℚ) / 2 ^ 20

def rdn12 (q : ℚ) : ℚ := (⌊q * 10 ^ 12⌋ : ℚ) / 10 ^ 12

def pgParams (B : ZBox) (gP lB : AZ) : PGQ :=
  let L : ℚ := 26707200
  let M : ℚ := 80000
  let num := azSub lB gP
  let d1 : ℚ := mxbZ (azSub gP sXYUZ) B
  let d2 : ℚ := mxbZ (azSub lB sXYUZ) B
  let sl : ℚ := mnbZ (azSub lB sXYUZ) B
  let x0 : ℚ := B.x0 / M
  let x1 : ℚ := B.x1 / M
  let y0 : ℚ := B.y0 / M
  let y1 : ℚ := B.y1 / M
  let u0 : ℚ := B.u0 / M
  let u1 : ℚ := B.u1 / M
  ⟨num.1 / (L * M), num.2.1 / L, num.2.2.1 / L, num.2.2.2 / L,
    gP.1 / (L * M), gP.2.1 / L - 1, gP.2.2.1 / L - 1,
    lB.1 / (L * M), lB.2.1 / L - 1, lB.2.2.1 / L - 1, lB.2.2.2 / L - 1,
    rdnB (1 / (x1 * y1 * u1 * (d1 / (L * M)) * (d2 / (L * M)))),
    rdnB (1 / (d1 / (L * B.u0) * x1 * y1 * u1 * u1)),
    rupB (1 / (sl / (L * B.u1) * x0 * y0 * u0 * u0))⟩

def PGQ.Rq (c : PGQ) (x y : ℚ) : ℚ := c.r0 + c.rx * x + c.ry * y
def PGQ.tq (c : PGQ) (x y u : ℚ) : ℚ := c.Rq x y / u + (c.ρ - 1)

/-- Rational lower bound of `PGL.val` (per unit volume). -/
def PGQ.valq (c : PGQ) (u0 u1 y0 y1 x0 x1 : ℚ) : ℚ :=
  let xc := (x0 + x1) / 2
  let yc := (y0 + y1) / 2
  let uc := (u0 + u1) / 2
  c.cM * (c.n0 + c.nx * xc + c.ny * yc + c.nu * uc) +
    c.cP * gtLo ((c.q0 + c.qx * xc + c.qy * yc) / uc - 2) -
    c.cN * (((gtUp (c.tq x0 y0 u0) + gtUp (c.tq x0 y0 u1)) +
      (gtUp (c.tq x0 y1 u0) + gtUp (c.tq x0 y1 u1))) +
      ((gtUp (c.tq x1 y0 u0) + gtUp (c.tq x1 y0 u1)) +
      (gtUp (c.tq x1 y1 u0) + gtUp (c.tq x1 y1 u1)))) / 8

def pgFinOk (B : ZBox) (gP lB : AZ) (c : PGQ) : Bool :=
  let L : ℚ := 26707200
  let M : ℚ := 80000
  decide ((mxbZ (azSub gP sXYUZ) B : ℚ) / (L * B.u0) ≤ 5 ∧
    (mxbZ (azSub lB sXYUZ) B : ℚ) / (L * B.u0) ≤ 5 ∧
    0 < c.valq (B.u0 / M) (B.u1 / M) (B.y0 / M) (B.y1 / M) (B.x0 / M) (B.x1 / M))

/-- Extra checks used by the integration step (`Q ≥ 0`, signs, table ranges). -/
def pgExtraOk (B : ZBox) (gP : AZ) (c : PGQ) : Bool :=
  let M : ℚ := 80000
  let x0 : ℚ := B.x0 / M
  let x1 : ℚ := B.x1 / M
  let y0 : ℚ := B.y0 / M
  let y1 : ℚ := B.y1 / M
  let u0 : ℚ := B.u0 / M
  let u1 : ℚ := B.u1 / M
  decide (0 ≤ mnbZ (pgQ0 gP) B ∧ 0 ≤ c.cP ∧ 0 ≤ c.cN ∧
    (c.q0 + c.qx * ((x0 + x1) / 2) + c.qy * ((y0 + y1) / 2)) / ((u0 + u1) / 2) - 2 ≤ 4 ∧
    c.tq x0 y0 u0 ≤ 4 ∧ c.tq x0 y0 u1 ≤ 4 ∧ c.tq x0 y1 u0 ≤ 4 ∧ c.tq x0 y1 u1 ≤ 4 ∧
    c.tq x1 y0 u0 ≤ 4 ∧ c.tq x1 y0 u1 ≤ 4 ∧ c.tq x1 y1 u0 ≤ 4 ∧ c.tq x1 y1 u1 ≤ 4)

/-- All checks of a cell. -/
def pgOk (dm : ZDom) (B : ZBox) : Bool :=
  pgIntOk dm B (pgGP B) (pgLB B) &&
    (pgFinOk B (pgGP B) (pgLB B) (pgParams B (pgGP B) (pgLB B)) &&
      pgExtraOk B (pgGP B) (pgParams B (pgGP B) (pgLB B)))

/-- The rounded cell value (meaningful when `pgOk`). -/
def pgRaw (B : ZBox) : ℚ :=
  rdn12 ((B.x1 - B.x0) * (B.y1 - B.y0) * (B.u1 - B.u0) / 80000 ^ 3 *
    (pgParams B (pgGP B) (pgLB B)).valq (B.u0 / 80000) (B.u1 / 80000) (B.y0 / 80000)
      (B.y1 / 80000) (B.x0 / 80000) (B.x1 / 80000) * 10 ^ 6) / 10 ^ 6

/-- Keep a value only if the checks pass and it is positive. -/
def pgPick (b : Bool) (r : ℚ) : ℚ := if b && decide (0 < r) then r else 0

/-- The cell's contribution (`0` if a check fails or the bound is not positive). -/
def pgVal (dm : ZDom) (B : ZBox) : ℚ := pgPick (pgOk dm B) (pgRaw B)

end Goldbach1745928.V7.Weight
