import Goldbach1745928.V7.Upper.Num.G4Check
import Goldbach1745928.V7.Upper.Num.IntForm

/-! # Integer form of the `G₄` leaf checks

`okZ B d = true → okQ B.toBx d.toLeaf = true` (`okZ_sound`). Everything except the three
log-series signs is evaluated on integers. -/

namespace Goldbach1745928.V7.Upper.Num

open Sieve

structure PieceZ where
  a : Z4
  b : Z4
  c : Z4
  g : Option Z4

namespace PieceZ

def toPiece (p : PieceZ) : Piece := ⟨p.a.toA4, p.b.toA4, p.c.toA4, p.g.map Z4.toA4⟩

def lowOK (p : PieceZ) (L : Z4) (B : Bz) : Bool :=
  decide (0 ≤ (p.a.sub L).lowZ B) && decide (0 ≤ (p.b.sub L).lowZ B) &&
    decide (0 ≤ (p.c.sub L).lowZ B) &&
    match p.g with
    | none => true
    | some G => decide (0 ≤ (p.a.sub G).lowZ B) && decide (0 ≤ (p.b.sub G).lowZ B) &&
        decide (0 ≤ (p.c.sub G).lowZ B)

def linesOK (p : PieceZ) (l : Z4) (B : Bz) : Bool :=
  decide (0 ≤ (l.sub p.a).lowZ B) || decide (0 ≤ (l.sub p.b).lowZ B) ||
    decide (0 ≤ (l.sub p.c).lowZ B)

def offOK (p : PieceZ) (G : Z4) (B : Bz) : Bool :=
  decide (0 < (G.sub p.a).lowZ B) || decide (0 < (G.sub p.b).lowZ B) ||
    decide (0 < (G.sub p.c).lowZ B)

def upOK (p : PieceZ) (l : Z4) (B : Bz) : Bool :=
  match p.g with
  | none => p.linesOK l B
  | some G => decide (0 ≤ l.lowZ B) && (p.linesOK l B || p.offOK G B)

theorem lowOK_eq (p : PieceZ) (L : Z4) (B : Bz) :
    p.lowOK L B = p.toPiece.lowOK L.toA4 B.toBx := by
  cases hg : p.g <;>
    simp [lowOK, Piece.lowOK, toPiece, hg, Z4.nonneg_iff, Z4.sub_toA4]

theorem upOK_eq (p : PieceZ) (l : Z4) (B : Bz) :
    p.upOK l B = p.toPiece.upOK l.toA4 B.toBx := by
  cases hg : p.g <;>
    simp [upOK, Piece.upOK, linesOK, Piece.linesOK, offOK, Piece.offOK, toPiece, hg,
      Z4.nonneg_iff, Z4.pos_iff, Z4.sub_toA4]

end PieceZ

/-- `M = 1068288000`. -/
def Mz : ℤ := 1068288000

def vPieceZ (c0 c1 c2 c3 : ℤ) (g : Option Z4) : PieceZ :=
  ⟨⟨534144000 * 2 ^ 30, 534144000 * c0, 534144000 * c1, 534144000 * c2, 534144000 * c3⟩,
    ⟨876544000 * 2 ^ 30, -931328000 * c0, -931328000 * c1, -931328000 * c2, -931328000 * c3⟩,
    ⟨951444000 * 2 ^ 30, -1602432000 * c0, -1602432000 * c1, -1602432000 * c2, -1602432000 * c3⟩,
    g⟩

def wPieceZ (sw : Bool) : PieceZ :=
  if sw then ⟨⟨658944000 * 2 ^ 30, 0, -339456000, 0, 0⟩, ⟨638469000 * 2 ^ 30, 0, -400608000, 0, 0⟩,
      ⟨Mz * 2 ^ 30, 0, 0, -2 * Mz, 0⟩, some ⟨534144000 * 2 ^ 30, 534144000, 0, 0, 0⟩⟩
  else ⟨⟨658944000 * 2 ^ 30, 0, 0, -339456000, 0⟩, ⟨638469000 * 2 ^ 30, 0, 0, -400608000, 0⟩,
      ⟨Mz * 2 ^ 30, 0, -2 * Mz, 0, 0⟩, some ⟨534144000 * 2 ^ 30, 534144000, 0, 0, 0⟩⟩

def capPiecesZ : List PieceZ :=
  [vPieceZ 1 0 0 0 none, vPieceZ 0 1 0 0 none, vPieceZ 1 1 0 0 none, vPieceZ 1 1 1 0 none,
    wPieceZ false, wPieceZ true, vPieceZ 1 0 1 0 (some ⟨0, Mz, 2 * Mz, Mz, 0⟩),
    vPieceZ 0 1 1 0 (some ⟨0, 2 * Mz, Mz, Mz, 0⟩)]

end Goldbach1745928.V7.Upper.Num

namespace Goldbach1745928.V7.Upper.Num

theorem capPiecesZ_map : capPiecesZ.map PieceZ.toPiece = capPieces := by
  simp only [capPiecesZ, capPieces, vPieceZ, wPieceZ, vPiece, wPiece, List.map, PieceZ.toPiece,
    Z4.toA4, Option.map, Mq, Sq, Mz, if_true, if_false, Bool.false_eq_true]
  norm_num

end Goldbach1745928.V7.Upper.Num

namespace Goldbach1745928.V7.Upper.Num

structure G4LeafZ where
  i0 : Bool
  i1 : Bool
  i2 : Bool
  L : ℤ
  U : ℤ
  c : ℤ
  kL : ℕ
  lp : ℕ
  ll : ℕ
  kX : ℕ
  k0 : ℕ
  kx0 : ℕ
  kx1 : ℕ
  nlog : ℕ
  vl : ℕ

namespace G4LeafZ

def toLeaf (d : G4LeafZ) : G4Leaf :=
  ⟨d.i0, d.i1, d.i2, d.L / (Mq * Sq), d.U / (Mq * Sq), d.c / (Mq * Sq), d.kL, d.lp, d.ll, d.kX,
    d.k0, d.kx0, d.kx1, d.nlog, d.vl⟩

def indZ (b : Bool) : ℤ := if b then 1 else 0

def cstZ (c : ℤ) : Z4 := ⟨c, 0, 0, 0, 0⟩

def inI (d : G4LeafZ) : Fin 4 → Bool := ![d.i0, d.i1, d.i2, true]

def E (d : G4LeafZ) (j : Fin 4) : Z4 :=
  let co : Fin 4 → ℤ := fun i => indZ (d.inI i) + indZ (decide (i < j) && !d.inI i) +
    2 * indZ (decide (i = j))
  ⟨0, Mz * co 0, Mz * co 1, Mz * co 2, Mz * co 3⟩

def sumS : Z4 := ⟨0, Mz, Mz, Mz, Mz⟩

def ell (d : G4LeafZ) : Z4 :=
  match capPiecesZ[d.lp]? with
  | some p => if d.ll = 0 then p.a else if d.ll = 1 then p.b else p.c
  | none => cstZ d.U

def vPZ (d : G4LeafZ) : PieceZ := vPieceZ (indZ d.i0) (indZ d.i1) (indZ d.i2) 1 none
def lamZ (d : G4LeafZ) : Z4 :=
  if d.vl = 0 then d.vPZ.a else if d.vl = 1 then d.vPZ.b else if d.vl = 2 then d.vPZ.c
  else cstZ d.c

def t3Z (k : ℕ) : Z4 := ⟨0, 0, 0, 0, 1068288 * k⟩

def DMZ : Z4 := ⟨1, Mz, Mz, 3 * Mz, 0⟩

def validB (B : Bz) (d : G4LeafZ) : Bool :=
  decide (0 < B.l3) && decide (B.l0 < B.h0) && decide (B.l1 < B.h1) && decide (B.l2 < B.h2) &&
    decide (B.l3 < B.h3) && decide (B.h3 ≤ B.l2) && decide (B.h2 ≤ B.l1) && decide (B.h1 ≤ B.l0) &&
    decide (B.h0 ≤ 209715200) &&
    (match capPiecesZ[d.kL]? with
      | some p => p.lowOK DMZ B
      | none => false) &&
    capPiecesZ.all (fun p => p.upOK (d.vPZ.a.sub (cstZ 1)) B) &&
    capPiecesZ.all (fun p => p.upOK (d.vPZ.b.sub (cstZ 1)) B) &&
    capPiecesZ.all (fun p => p.upOK (d.vPZ.c.sub (cstZ 1)) B) &&
    [0, 1, 2].all (fun j : Fin 4 => d.inI j || d.vPZ.lowOK ((d.E j).sub (cstZ (-1))) B)

def okZ (B : Bz) (d : G4LeafZ) : Bool :=
  let l := d.ell
  let al := l.sub sumS
  let be := d.lamZ.sub sumS
  validB B d && capPiecesZ.all (fun p => p.upOK l B) &&
    decide (1000 ≤ d.kX) && decide (1000 < d.k0) && decide (d.k0 ≤ 12000) &&
    decide (1000 ≤ d.kx0) && decide (d.kx0 < d.kx1) && decide (d.kx1 ≤ 12000) &&
    decide (0 ≤ (al.sub (t3Z d.kX)).lowZ B) &&
    decide (0 ≤ (be.sub (t3Z d.kx0)).lowZ B) &&
    decide (0 ≤ ((t3Z d.kx1).sub be).lowZ B) &&
    decide (0 ≤ logLo B.toBx.l0 B.toBx.h0 d.nlog) && decide (0 ≤ logLo B.toBx.l1 B.toBx.h1 d.nlog) &&
    decide (0 ≤ logLo B.toBx.l2 B.toBx.h2 d.nlog) && d.vPZ.lowOK d.lamZ B

end G4LeafZ

end Goldbach1745928.V7.Upper.Num

namespace Goldbach1745928.V7.Upper.Num

namespace G4LeafZ

theorem cstZ_toA4 (c : ℤ) : (cstZ c).toA4 = A4.cst ((c : ℚ) / (Mq * Sq)) := by
  simp [cstZ, Z4.toA4, A4.cst]

theorem indZ_cast (b : Bool) : ((indZ b : ℤ) : ℚ) = G4Leaf.ind b := by
  cases b <;> simp [indZ, G4Leaf.ind]

theorem vPieceZ_toPiece (c0 c1 c2 c3 : ℤ) :
    (vPieceZ c0 c1 c2 c3 none).toPiece = vPiece c0 c1 c2 c3 none := by
  simp only [vPieceZ, vPiece, PieceZ.toPiece, Z4.toA4, Option.map, Mq, Sq]
  push_cast
  simp only [Piece.mk.injEq, A4.mk.injEq, and_true]
  and_intros
  all_goals ring

theorem vPZ_toPiece (d : G4LeafZ) : d.vPZ.toPiece = d.toLeaf.vP := by
  simp only [vPZ, G4Leaf.vP, vPieceZ_toPiece, indZ_cast, Int.cast_one, toLeaf]

theorem lamZ_toA4 (d : G4LeafZ) : d.lamZ.toA4 = d.toLeaf.lamA := by
  have e := vPZ_toPiece d
  simp only [PieceZ.toPiece] at e
  unfold G4Leaf.lamA
  rw [← e, show d.toLeaf.vl = d.vl from rfl, show d.toLeaf.c = (d.c : ℚ) / (Mq * Sq) from rfl]
  unfold lamZ
  split_ifs <;> simp [cstZ_toA4]

theorem sumS_toA4 : sumS.toA4 = G4Leaf.sumS := by
  simp only [sumS, G4Leaf.sumS, Z4.toA4, Mz, Mq, A4.mk.injEq]; norm_num

theorem t3Z_toA4 (k : ℕ) : (t3Z k).toA4 = ⟨0, 0, 0, 0, (k : ℚ) / 1000⟩ := by
  simp only [t3Z, Z4.toA4, Mq, A4.mk.injEq]; push_cast; refine ⟨by simp, by simp, by simp, by simp, ?_⟩
  ring

theorem cast_ite10 (p : Prop) [Decidable p] :
    (((if p then (1 : ℤ) else 0 : ℤ)) : ℚ) = if p then 1 else 0 := by
  split_ifs <;> simp

theorem E_toA4 (d : G4LeafZ) (j : Fin 4) : (d.E j).toA4 = d.toLeaf.E j := by
  have hM : (Mz : ℚ) / Mq = 1 := by norm_num [Mz, Mq]
  simp only [E, G4Leaf.E, Z4.toA4, toLeaf, inI]
  push_cast
  simp only [A4.mk.injEq]
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩ <;>
    (rw [mul_div_right_comm, hM, one_mul]; simp only [indZ_cast])

theorem getElem?_capPieces (k : ℕ) :
    capPieces[k]? = (capPiecesZ[k]?).map PieceZ.toPiece := by
  rw [← capPiecesZ_map, List.getElem?_map]

theorem ell_toA4 (d : G4LeafZ) : d.ell.toA4 = d.toLeaf.ell := by
  simp only [ell, G4Leaf.ell, getElem?_capPieces, toLeaf]
  cases h : capPiecesZ[d.lp]? with
  | none => simp [cstZ_toA4]
  | some p =>
    simp only [Option.map, PieceZ.toPiece]
    split_ifs <;> simp_all

theorem all_upOK (l : Z4) (B : Bz) :
    capPiecesZ.all (fun p => p.upOK l B) = capPieces.all (fun p => p.upOK l.toA4 B.toBx) := by
  rw [← capPiecesZ_map, List.all_map]
  congr 1; funext p; simp [PieceZ.upOK_eq]

end G4LeafZ

end Goldbach1745928.V7.Upper.Num

namespace Goldbach1745928.V7.Upper.Num

namespace G4LeafZ

theorem lt_iff_S {a b : ℤ} : (a : ℚ) / Sq < b / Sq ↔ a < b := by
  rw [div_lt_div_iff_of_pos_right Sq_pos]; exact_mod_cast Iff.rfl

theorem le_iff_S {a b : ℤ} : (a : ℚ) / Sq ≤ b / Sq ↔ a ≤ b := by
  rw [div_le_div_iff_of_pos_right Sq_pos]; exact_mod_cast Iff.rfl

theorem mq_cst : (cstZ 1).toA4 = A4.cst G4Leaf.mq := by
  rw [cstZ_toA4]; norm_num [G4Leaf.mq, Mq, Sq]

theorem mq_cst_neg : (cstZ (-1)).toA4 = A4.cst (-G4Leaf.mq) := by
  rw [cstZ_toA4]; norm_num [G4Leaf.mq, Mq, Sq]

theorem DMZ_toA4 : DMZ.toA4 = G4Leaf.DM := by
  simp only [DMZ, G4Leaf.DM, G4Leaf.mq, Z4.toA4, Mz, Mq, Sq, A4.mk.injEq]; norm_num

theorem validB_sound {B : Bz} {d : G4LeafZ} (h : validB B d = true) :
    G4Leaf.validB B.toBx d.toLeaf = true := by
  have hP := vPZ_toPiece d
  have hPa : d.vPZ.a.toA4 = d.toLeaf.vP.a := by rw [← hP]; rfl
  have hPb : d.vPZ.b.toA4 = d.toLeaf.vP.b := by rw [← hP]; rfl
  have hPc : d.vPZ.c.toA4 = d.toLeaf.vP.c := by rw [← hP]; rfl
  simp only [validB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h12⟩, ha⟩, hb⟩, hc⟩, h15⟩ := h
  simp only [G4Leaf.validB, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [Bz.toBx]; exact div_pos (by exact_mod_cast h1) Sq_pos
  · exact lt_iff_S.2 h2
  · exact lt_iff_S.2 h3
  · exact lt_iff_S.2 h4
  · exact lt_iff_S.2 h5
  · exact le_iff_S.2 h6
  · exact le_iff_S.2 h7
  · exact le_iff_S.2 h8
  · simp only [Bz.toBx, Sq]; rw [div_le_iff₀ (by norm_num)]
    have : (B.h0 : ℚ) ≤ 209715200 := by exact_mod_cast h9
    linarith
  · rw [getElem?_capPieces]
    simp only [toLeaf]
    revert h12
    cases capPiecesZ[d.kL]? with
    | none => simp
    | some p => simp only [Option.map]; intro h; rw [PieceZ.lowOK_eq, DMZ_toA4] at h; exact h
  · rw [all_upOK, Z4.sub_toA4, mq_cst, hPa] at ha; exact ha
  · rw [all_upOK, Z4.sub_toA4, mq_cst, hPb] at hb; exact hb
  · rw [all_upOK, Z4.sub_toA4, mq_cst, hPc] at hc; exact hc
  · simp only [List.all_eq_true] at h15 ⊢
    intro j hj
    have := h15 j hj
    simp only [Bool.or_eq_true] at this ⊢
    rcases this with h | h
    · left; simpa [inI, G4Leaf.inI, toLeaf] using h
    · right
      rw [PieceZ.lowOK_eq, Z4.sub_toA4, mq_cst_neg, E_toA4, hP] at h
      exact h

end G4LeafZ

end Goldbach1745928.V7.Upper.Num

namespace Goldbach1745928.V7.Upper.Num

namespace G4LeafZ

theorem okZ_sound {B : Bz} {d : G4LeafZ} (h : okZ B d = true) :
    G4Leaf.okQ B.toBx d.toLeaf = true := by
  unfold okZ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩,
    h15⟩ := h
  unfold G4Leaf.okQ
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  rw [Z4.nonneg_iff, Z4.sub_toA4, Z4.sub_toA4, ell_toA4, sumS_toA4, t3Z_toA4] at h9
  rw [Z4.nonneg_iff, Z4.sub_toA4, Z4.sub_toA4, lamZ_toA4, sumS_toA4, t3Z_toA4] at h10
  rw [Z4.nonneg_iff, Z4.sub_toA4, Z4.sub_toA4, lamZ_toA4, sumS_toA4, t3Z_toA4] at h11
  rw [PieceZ.lowOK_eq, vPZ_toPiece, lamZ_toA4] at h15
  rw [all_upOK, ell_toA4] at h2
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨validB_sound h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩,
    h12⟩, h13⟩, h14⟩, h15⟩

end G4LeafZ

end Goldbach1745928.V7.Upper.Num
