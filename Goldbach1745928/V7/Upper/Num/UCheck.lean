import Goldbach1745928.V7.Upper.Num.UBox
import Goldbach1745928.V7.Upper.Num.G4Int

/-! # The kernel checker for one `U` cell

A leaf `ULeaf` on a box `B : B3` (coordinates `x = t₀ > y = t₁ > z = t₂`) gives an upper bound
of `∫_{B ∩ D} (𝔣(A) - 𝔣(B)) / (x y z²)`, `A = (Θ - s)/z`, `B = (T₃ - s)/z`, `s = x + y + z`.

* `ℓ = ell`: an affine minorant of `T₃` on the box (a line of the piece `lp`, or the constant
  `kc/10⁶` when `ll = 3`), checked by `Piece.lowOK` (pieces other than `v(x)` need `x ≤ μ`).
* `A ∈ [Amin, Amax]`, `Bℓ = (ℓ - s)/z ∈ [Bmin, Bmax]` from the box.
* `𝔣(A) ≤ ψ(A)`, `ψ = max 0 (tangent at k0/1000)`, convex, so `𝔣(A) ≤ chord of ψ`.
* `𝔣(Bℓ) ≥ g(Bℓ)`, `g` the chord of the lower table values at `kp, kq` (constant if `kq = 0`).
* modes: 0 affine bound (exact cell integral), 1 constant bound, 2 exponential bound
  `e² e^{-Bmin}`, 3 zero (`Amax ≤ 2`). kinds: 0 box, 1 `y < x` with equal `x, y` sides,
  2 `z < y` with equal `y, z` sides, 3 both (only `y < x` is used). -/

namespace Goldbach1745928.V7.Upper.Num

open Sieve

structure ULeaf where
  mode : ℕ
  kind : ℕ
  lp : ℕ
  ll : ℕ
  kc : ℤ
  k0 : ℕ
  kp : ℕ
  kq : ℕ
  n : ℕ
  nlog : ℕ
  deriving Repr

namespace ULeaf

def ell (d : ULeaf) : A4 :=
  match capPieces[d.lp]? with
  | some p => if d.ll = 0 then p.a else if d.ll = 1 then p.b else if d.ll = 2 then p.c
      else A4.cst ((d.kc : ℚ) / 10 ^ 6)
  | none => A4.cst 0

/-- `T₃ ≥ ℓ` on the box. -/
def lowT (B : B3) (d : ULeaf) : Bool :=
  (decide (d.lp = 0) || decide (B.h0 ≤ 25 / 128)) &&
  match capPieces[d.lp]? with
  | some p => p.lowOK d.ell B.toBx
  | none => false

def neg (a : A4) : A4 := ⟨-a.k, -a.x0, -a.x1, -a.x2, -a.x3⟩

def high (a : A4) (B : B3) : ℚ := -(neg a).low B.toBx

def divLo (B : B3) (q : ℚ) : ℚ := if 0 ≤ q then q / B.h2 else q / B.l2
def divHi (B : B3) (q : ℚ) : ℚ := if 0 ≤ q then q / B.l2 else q / B.h2

def ΘQ : ℚ := 299 / 500

/-- `Θ - x - y`. -/
def nA : A4 := ⟨ΘQ, -1, -1, 0, 0⟩

/-- `ℓ - x - y - c₂ z` without the `z` part: `k + (c₀-1) x + (c₁-1) y`. -/
def nB (d : ULeaf) : A4 := ⟨d.ell.k, d.ell.x0 - 1, d.ell.x1 - 1, 0, 0⟩

def cB (d : ULeaf) : ℚ := d.ell.x2 - 1

def Amin (B : B3) : ℚ := divLo B (nA.low B.toBx) - 1
def Amax (B : B3) : ℚ := divHi B (high nA B) - 1
def Bmin (B : B3) (d : ULeaf) : ℚ := divLo B ((nB d).low B.toBx) + d.cB
def Bmax (B : B3) (d : ULeaf) : ℚ := divHi B (high (nB d) B) + d.cB

def Qs : ℚ := 10 ^ 14
def s0 (d : ULeaf) : ℚ := (d.k0 : ℚ) / 1000
def fu0 (d : ULeaf) : ℚ := ((G4Leaf.rowF d.k0).fu : ℚ) / Qs
def dl (d : ULeaf) : ℚ := (((G4Leaf.rowF (d.k0 - 1000)).Fl : ℚ) / Qs - ((G4Leaf.rowF d.k0).fu : ℚ) / Qs) / d.s0
def du (d : ULeaf) : ℚ := (((G4Leaf.rowF (d.k0 - 1000)).Fu : ℚ) / Qs - ((G4Leaf.rowF d.k0).fl : ℚ) / Qs) / d.s0

def TtanQ (d : ULeaf) (x : ℚ) : ℚ := d.fu0 + d.dl * (x - d.s0) + (d.du - d.dl) * max 0 (x - d.s0)
def psiQ (d : ULeaf) (x : ℚ) : ℚ := max 0 (d.TtanQ x)

def pa (B : B3) (d : ULeaf) : ℚ := d.psiQ (Amin B)
def pb (B : B3) (d : ULeaf) : ℚ := d.psiQ (Amax B)
def ma (B : B3) (d : ULeaf) : ℚ := (pb B d - pa B d) / (Amax B - Amin B)

def p (d : ULeaf) : ℚ := (d.kp : ℚ) / 1000
def q (d : ULeaf) : ℚ := (d.kq : ℚ) / 1000
def flp (d : ULeaf) : ℚ := ((G4Leaf.rowF d.kp).fl : ℚ) / Qs
def flq (d : ULeaf) : ℚ := ((G4Leaf.rowF d.kq).fl : ℚ) / Qs
def sig (d : ULeaf) : ℚ := if d.kq = 0 then 0 else (d.flq - d.flp) / (d.q - d.p)

/-- The checks of the upper bound of `𝔣(A)` (tangent table point). -/
def okA (B : B3) (d : ULeaf) : Bool :=
  decide (2000 < d.k0) && decide (d.k0 ≤ 12000) && decide (d.dl ≤ d.du) &&
    decide (Amin B < Amax B)

/-- The checks of the lower bound of `𝔣(Bℓ)`. -/
def okB (B : B3) (d : ULeaf) : Bool :=
  decide (2000 ≤ d.kp) && decide (d.kp ≤ 12000) &&
    (decide (d.p ≤ Bmin B d) || (decide (d.kp = 2000) && decide (d.flp ≤ 0))) &&
    (decide (d.kq = 0) || (decide (d.kp < d.kq) && decide (d.kq ≤ 12000) &&
      decide (Bmax B d ≤ d.q) && decide (0 ≤ d.sig)))

/-- Upper bound `C · P` for `P ∈ [lo, hi]`. -/
def monoU (C lo hi : ℚ) : ℚ := if 0 ≤ C then C * hi else C * lo

/-- Coefficients of the affine majorant `K + (g₀ + g₁ x + g₂ y)/z`. -/
def Kc (B : B3) (d : ULeaf) : ℚ :=
  pa B d - ma B d * Amin B - ma B d - d.flp + d.sig * d.p - d.sig * d.cB
def g0 (B : B3) (d : ULeaf) : ℚ := ma B d * ΘQ - d.sig * d.ell.k
def g1 (B : B3) (d : ULeaf) : ℚ := -ma B d - d.sig * (d.ell.x0 - 1)
def g2 (B : B3) (d : ULeaf) : ℚ := -ma B d - d.sig * (d.ell.x1 - 1)

def valAff (B : B3) (n : ℕ) (K g0 g1 g2 : ℚ) : ℚ :=
  let a0 := logLo B.l0 B.h0 n
  let b0 := logHi B.l0 B.h0 n
  let a1 := logLo B.l1 B.h1 n
  let b1 := logHi B.l1 B.h1 n
  let J2 := 1 / B.l2 - 1 / B.h2
  let J3 := (1 / B.l2 ^ 2 - 1 / B.h2 ^ 2) / 2
  monoU (K * J2 + J3 * g0) (a0 * a1) (b0 * b1) + monoU (J3 * g1 * (B.h0 - B.l0)) a1 b1 +
    monoU (J3 * g2 * (B.h1 - B.l1)) a0 b0

/-- Upper bound of `∫ w` over the cell (or its relevant part, by `kind`). -/
def massU (B : B3) (d : ULeaf) : ℚ :=
  let M := logHi B.l0 B.h0 d.nlog * logHi B.l1 B.h1 d.nlog * (1 / B.l2 - 1 / B.h2)
  if d.kind = 0 then M else if d.kind = 2 then B.h1 / B.l1 * M / 2 else M / 2

def kindOK (B : B3) (d : ULeaf) : Bool :=
  if d.kind = 0 then true
  else if d.kind = 1 then decide (B.l0 = B.l1) && decide (B.h0 = B.h1)
  else if d.kind = 2 then decide (B.l1 = B.l2) && decide (B.h1 = B.h2)
  else if d.kind = 3 then decide (B.l0 = B.l1) && decide (B.h0 = B.h1)
  else false

def boxOK (B : B3) (d : ULeaf) : Bool :=
  decide (0 < B.l0) && decide (0 < B.l1) && decide (0 < B.l2) && decide (B.l0 < B.h0) &&
    decide (B.l1 < B.h1) && decide (B.l2 < B.h2) && decide (0 ≤ logLo B.l0 B.h0 d.nlog) &&
    decide (0 ≤ logLo B.l1 B.h1 d.nlog) && kindOK B d

def ok (B : B3) (d : ULeaf) : Bool :=
  boxOK B d &&
  if d.mode = 0 then decide (d.kind = 0) && lowT B d && okA B d && okB B d
  else if d.mode = 1 then decide (d.kq = 0) && lowT B d && okA B d && okB B d
  else if d.mode = 2 then decide (1 ≤ d.n) && decide ((d.n : ℚ) ≤ Bmin B d) && lowT B d
  else if d.mode = 3 then decide (Amax B ≤ 2)
  else false

/-- The bound (valid when `ok`). -/
def val (B : B3) (d : ULeaf) : ℚ :=
  if d.mode = 0 then valAff B d.nlog (Kc B d) (g0 B d) (g1 B d) (g2 B d)
  else if d.mode = 1 then (max (pa B d) (pb B d) - d.flp) * massU B d
  else if d.mode = 2 then 739 / 100 * (3 / 8) ^ d.n * massU B d
  else 0

end ULeaf

end Goldbach1745928.V7.Upper.Num
