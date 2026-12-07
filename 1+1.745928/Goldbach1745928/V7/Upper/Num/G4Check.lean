import Goldbach1745928.V7.Upper.Num.Pieces
import Goldbach1745928.V7.Upper.Num.BoxInt
import Goldbach1745928.V7.Upper.Num.G4Point
import Goldbach1745928.V7.Upper.Num.ProfTree

/-! # The kernel checker for one `G₄` cell

A leaf `G4Leaf` on a box `B` describes a `four_endpoint.py` cell (subset `I ∋ 3`, constants
`L ≤ T₃ ≤ U < c`) together with the data of its minorant: an affine `ℓ ≥ T₃` (a line of one
piece of `V`, or the constant `U`), a lower bound `Xm` of `(ℓ - Σt)/t₃`, the tangent point `s0` of `𝓕` and `x0 < x1`
of the chord, and the number of log-series terms. `leafLB B d` is `some q` when all checks pass;
`q` is then a lower bound of `∫_{cell} G4int` (see `G4Sound.lean`). -/

namespace Goldbach1745928.V7.Upper.Num

open Sieve

structure G4Leaf where
  i0 : Bool
  i1 : Bool
  i2 : Bool
  L : ℚ
  U : ℚ
  c : ℚ
  kL : ℕ
  lp : ℕ
  ll : ℕ
  kX : ℕ
  k0 : ℕ
  kx0 : ℕ
  kx1 : ℕ
  nlog : ℕ
  vl : ℕ
  deriving Repr

namespace G4Leaf

def ind (b : Bool) : ℚ := if b then 1 else 0

/-- `∑_{i ∈ I} tᵢ` as an affine form. -/
def sI (d : G4Leaf) : A4 := ⟨0, ind d.i0, ind d.i1, ind d.i2, 1⟩

/-- `E_j = ∑_I t + ∑_{i<j, i∉I} tᵢ + 2 t_j` for `j ∉ I`. -/
def E (d : G4Leaf) (j : Fin 4) : A4 :=
  let inI : Fin 4 → Bool := ![d.i0, d.i1, d.i2, true]
  let co : Fin 4 → ℚ := fun i => ind (inI i) + ind (decide (i < j) && !inI i) +
    2 * ind (decide (i = j))
  ⟨0, co 0, co 1, co 2, co 3⟩

def inI (d : G4Leaf) : Fin 4 → Bool := ![d.i0, d.i1, d.i2, true]

def sumS : A4 := ⟨0, 1, 1, 1, 1⟩

def ell (d : G4Leaf) : A4 :=
  match capPieces[d.lp]? with
  | some p => if d.ll = 0 then p.a else if d.ll = 1 then p.b else p.c
  | none => A4.cst d.U

def smul (q : ℚ) (a : A4) : A4 := ⟨q * a.k, q * a.x0, q * a.x1, q * a.x2, q * a.x3⟩

def vP (d : G4Leaf) : Piece := vPiece (ind d.i0) (ind d.i1) (ind d.i2) 1 none

def Qs : ℚ := 10 ^ 14
def rowF (k : ℕ) : PRow := profTree.get 14 k

/-- The margin of the cell checks: one unit of the integer scale `M · 2^30`. -/
def mq : ℚ := 1 / (1068288000 * 2 ^ 30)

/-- `t₀ + t₁ + 3 t₂ + mq`. -/
def DM : A4 := ⟨mq, 1, 1, 3, 0⟩

/-- The validity checks of `FourthBox.Valid` (in rational form, margin `mq`). -/
def validB (B : Bx) (d : G4Leaf) : Bool :=
  decide (0 < B.l3) && decide (B.l0 < B.h0) && decide (B.l1 < B.h1) && decide (B.l2 < B.h2) &&
    decide (B.l3 < B.h3) && decide (B.h3 ≤ B.l2) && decide (B.h2 ≤ B.l1) && decide (B.h1 ≤ B.l0) &&
    decide (B.h0 ≤ 25 / 128) &&
    (match capPieces[d.kL]? with
      | some p => p.lowOK DM B
      | none => false) &&
    capPieces.all (fun p => p.upOK (d.vP.a.sub (A4.cst mq)) B) &&
    capPieces.all (fun p => p.upOK (d.vP.b.sub (A4.cst mq)) B) &&
    capPieces.all (fun p => p.upOK (d.vP.c.sub (A4.cst mq)) B) &&
    [0, 1, 2].all (fun j : Fin 4 => d.inI j || d.vP.lowOK ((d.E j).sub (A4.cst (-mq))) B)

/-- Monomial lower bound: `C · ∏ Λ` with `Λᵢ ∈ [loᵢ, hiᵢ]`, `0 ≤ loᵢ`. -/
def mono (C lo hi : ℚ) : ℚ := if 0 ≤ C then C * lo else C * hi

def Xm (d : G4Leaf) : ℚ := (d.kX : ℚ) / 1000
def s0 (d : G4Leaf) : ℚ := (d.k0 : ℚ) / 1000
def x0 (d : G4Leaf) : ℚ := (d.kx0 : ℚ) / 1000
def x1 (d : G4Leaf) : ℚ := (d.kx1 : ℚ) / 1000
def al (d : G4Leaf) : A4 := d.ell.sub sumS
/-- The affine lower bound of the fourth cap `v(s_I)` on the box: one of the three lines of
`v(s_I)` (`vl ∈ {0,1,2}`, checked to be the active line) or the constant `c`. -/
def lamA (d : G4Leaf) : A4 :=
  if d.vl = 0 then d.vP.a else if d.vl = 1 then d.vP.b else if d.vl = 2 then d.vP.c else A4.cst d.c
def be (d : G4Leaf) : A4 := d.lamA.sub sumS
def Fl0 (d : G4Leaf) : ℚ := ((rowF d.k0).Fl : ℚ) / Qs
def dl (d : G4Leaf) : ℚ := if d.k0 ≤ 3000 then -1 / d.s0 ^ 2 else
  (((rowF (d.k0 - 1000)).fl : ℚ) / Qs - ((rowF d.k0).Fu : ℚ) / Qs) / d.s0
def du (d : G4Leaf) : ℚ := if d.k0 ≤ 3000 then -1 / d.s0 ^ 2 else
  (((rowF (d.k0 - 1000)).fu : ℚ) / Qs - ((rowF d.k0).Fl : ℚ) / Qs) / d.s0
def Fu0 (d : G4Leaf) : ℚ := ((rowF d.kx0).Fu : ℚ) / Qs
def Fu1 (d : G4Leaf) : ℚ := ((rowF d.kx1).Fu : ℚ) / Qs
def mu (d : G4Leaf) : ℚ := (d.Fu1 - d.Fu0) / (d.x1 - d.x0)
def gam (d : G4Leaf) : A4 := (smul d.dl d.al).sub (smul d.mu d.be)
def Kc (d : G4Leaf) (g : A4) : ℚ :=
  d.Fl0 - (d.du - d.dl) * max 0 (d.s0 - d.Xm) - d.dl * d.s0 - d.Fu0 + d.mu * d.x0 + g.x3

/-- The value of the bound from `K` and `γ`. -/
def valF (B : Bx) (n : ℕ) (K : ℚ) (γ : A4) : ℚ :=
  let a0 := logLo B.l0 B.h0 n
  let b0 := logHi B.l0 B.h0 n
  let a1 := logLo B.l1 B.h1 n
  let b1 := logHi B.l1 B.h1 n
  let a2 := logLo B.l2 B.h2 n
  let b2 := logHi B.l2 B.h2 n
  let J2 := 1 / B.l3 - 1 / B.h3
  let J3 := (1 / B.l3 ^ 2 - 1 / B.h3 ^ 2) / 2
  mono (K * J2 + J3 * γ.k) (a0 * a1 * a2) (b0 * b1 * b2) +
      mono (J3 * γ.x0 * (B.h0 - B.l0)) (a1 * a2) (b1 * b2) +
      mono (J3 * γ.x1 * (B.h1 - B.l1)) (a0 * a2) (b0 * b2) +
      mono (J3 * γ.x2 * (B.h2 - B.l2)) (a0 * a1) (b0 * b1)

/-- The lower bound of `∫_{cell} G4int` (valid when `okQ`). -/
def valQ (B : Bx) (d : G4Leaf) : ℚ :=
  let γ := d.gam
  valF B d.nlog (d.Kc γ) γ

/-- All checks of a leaf. -/
def okQ (B : Bx) (d : G4Leaf) : Bool :=
  validB B d && capPieces.all (fun p => p.upOK d.ell B) &&
    decide (1000 ≤ d.kX) && decide (1000 < d.k0) && decide (d.k0 ≤ 12000) &&
    decide (1000 ≤ d.kx0) && decide (d.kx0 < d.kx1) && decide (d.kx1 ≤ 12000) &&
    decide (0 ≤ (d.al.sub ⟨0, 0, 0, 0, d.Xm⟩).low B) &&
    decide (0 ≤ (d.be.sub ⟨0, 0, 0, 0, d.x0⟩).low B) &&
    decide (0 ≤ ((⟨0, 0, 0, 0, d.x1⟩ : A4).sub d.be).low B) &&
    decide (0 ≤ logLo B.l0 B.h0 d.nlog) && decide (0 ≤ logLo B.l1 B.h1 d.nlog) &&
    decide (0 ≤ logLo B.l2 B.h2 d.nlog) && d.vP.lowOK d.lamA B

def leafLB (B : Bx) (d : G4Leaf) : Option ℚ := if okQ B d then some (valQ B d) else none

end G4Leaf

end Goldbach1745928.V7.Upper.Num
