import Goldbach1745928.V7.Upper.Num.Aff

/-! # The cap `V` as a maximum of eight guarded minima of affine forms

`Piece.val p t = min (min a b) c`, and for a guarded piece `0` unless `G ≤ min (min a b) c`.
`VCap_eq_pieces`: `VCap (t 0) (t 1) (t 2)` is the maximum of the eight pieces of `capPieces`.
Box checks: `Piece.lowOK` (a lower bound on the box) and `Piece.upOK` (an affine upper bound). -/

namespace Goldbach1745928.V7.Upper.Num

open Set

structure Piece where
  a : A4
  b : A4
  c : A4
  g : Option A4
  deriving DecidableEq, Repr

namespace Piece

noncomputable def val (p : Piece) (t : Fin 4 → ℝ) : ℝ :=
  match p.g with
  | none => min (min (p.a.ev t) (p.b.ev t)) (p.c.ev t)
  | some G => psiCap (min (min (p.a.ev t) (p.b.ev t)) (p.c.ev t)) (G.ev t)

/-- Lower bound `L ≤ val` on the box. -/
def lowOK (p : Piece) (L : A4) (B : Bx) : Bool :=
  decide (0 ≤ (p.a.sub L).low B) && decide (0 ≤ (p.b.sub L).low B) &&
    decide (0 ≤ (p.c.sub L).low B) &&
    match p.g with
    | none => true
    | some G => decide (0 ≤ (p.a.sub G).low B) && decide (0 ≤ (p.b.sub G).low B) &&
        decide (0 ≤ (p.c.sub G).low B)

/-- Upper bound `val ≤ ℓ` on the box. -/
def linesOK (p : Piece) (l : A4) (B : Bx) : Bool :=
  decide (0 ≤ (l.sub p.a).low B) || decide (0 ≤ (l.sub p.b).low B) ||
    decide (0 ≤ (l.sub p.c).low B)

def offOK (p : Piece) (G : A4) (B : Bx) : Bool :=
  decide (0 < (G.sub p.a).low B) || decide (0 < (G.sub p.b).low B) ||
    decide (0 < (G.sub p.c).low B)

def upOK (p : Piece) (l : A4) (B : Bx) : Bool :=
  match p.g with
  | none => p.linesOK l B
  | some G => decide (0 ≤ l.low B) && (p.linesOK l B || p.offOK G B)

theorem lowOK_sound {p : Piece} {L : A4} {B : Bx} (h : p.lowOK L B = true) {t : Fin 4 → ℝ}
    (ht : B.Mem t) : L.ev t ≤ p.val t := by
  unfold lowOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha, hb⟩, hc⟩, hg⟩ := h
  have ea := A4.le_of_low ht ha
  have eb := A4.le_of_low ht hb
  have ec := A4.le_of_low ht hc
  have hm : L.ev t ≤ min (min (p.a.ev t) (p.b.ev t)) (p.c.ev t) := le_min (le_min ea eb) ec
  unfold val
  cases hG : p.g with
  | none => exact hm
  | some G =>
    rw [hG] at hg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨ga, gb⟩, gc⟩ := hg
    have : G.ev t ≤ min (min (p.a.ev t) (p.b.ev t)) (p.c.ev t) :=
      le_min (le_min (A4.le_of_low ht ga) (A4.le_of_low ht gb)) (A4.le_of_low ht gc)
    simp only [psiCap, if_pos this]; exact hm

theorem linesOK_sound {p : Piece} {l : A4} {B : Bx} (h : p.linesOK l B = true)
    {t : Fin 4 → ℝ} (ht : B.Mem t) : min (min (p.a.ev t) (p.b.ev t)) (p.c.ev t) ≤ l.ev t := by
  unfold linesOK at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (hh | hh) | hh
  · exact (min_le_left _ _).trans ((min_le_left _ _).trans (A4.le_of_low ht hh))
  · exact (min_le_left _ _).trans ((min_le_right _ _).trans (A4.le_of_low ht hh))
  · exact (min_le_right _ _).trans (A4.le_of_low ht hh)

theorem offOK_sound {p : Piece} {G : A4} {B : Bx} (h : p.offOK G B = true)
    {t : Fin 4 → ℝ} (ht : B.Mem t) : min (min (p.a.ev t) (p.b.ev t)) (p.c.ev t) < G.ev t := by
  unfold offOK at h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (hh | hh) | hh
  · exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (A4.lt_of_low ht hh))
  · exact (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (A4.lt_of_low ht hh))
  · exact (min_le_right _ _).trans_lt (A4.lt_of_low ht hh)

theorem upOK_sound {p : Piece} {l : A4} {B : Bx} (h : p.upOK l B = true) {t : Fin 4 → ℝ}
    (ht : B.Mem t) : p.val t ≤ l.ev t := by
  unfold upOK at h
  unfold val
  cases hG : p.g with
  | none => rw [hG] at h; exact linesOK_sound h ht
  | some G =>
    rw [hG] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hl0, hh⟩ := h
    have h0 : (0 : ℝ) ≤ l.ev t := by
      have := l.low_le ht
      have h' : (0 : ℝ) ≤ (l.low B : ℝ) := by exact_mod_cast hl0
      linarith
    simp only [psiCap]
    rcases hh with hh | hh
    · split_ifs
      · exact linesOK_sound hh ht
      · exact h0
    · rw [if_neg (not_le.mpr (offOK_sound hh ht))]; exact h0

end Piece

/-- The three lines of `v(c₀t₀ + c₁t₁ + c₂t₂ + c₃t₃)`. -/
def vPiece (c0 c1 c2 c3 : ℚ) (g : Option A4) : Piece :=
  ⟨⟨1 / 2, c0 / 2, c1 / 2, c2 / 2, c3 / 2⟩, ⟨32 / 39, -34 * c0 / 39, -34 * c1 / 39, -34 * c2 / 39,
    -34 * c3 / 39⟩, ⟨57 / 64, -3 * c0 / 2, -3 * c1 / 2, -3 * c2 / 2, -3 * c3 / 2⟩, g⟩

theorem vPiece_min (c0 c1 c2 c3 : ℚ) (g : Option A4) (t : Fin 4 → ℝ) :
    min (min ((vPiece c0 c1 c2 c3 g).a.ev t) ((vPiece c0 c1 c2 c3 g).b.ev t))
      ((vPiece c0 c1 c2 c3 g).c.ev t) =
      vCap (c0 * t 0 + c1 * t 1 + c2 * t 2 + c3 * t 3) := by
  simp only [vPiece, A4.ev, vCap]; push_cast
  refine congrArg₂ min (congrArg₂ min ?_ ?_) ?_ <;> ring

/-- `w(t₀, t₁, t₂)` (`sw = false`) or `w(t₀, t₂, t₁)` (`sw = true`). -/
def wPiece (sw : Bool) : Piece :=
  if sw then ⟨⟨66 / 107, 0, -34 / 107, 0, 0⟩, ⟨153 / 256, 0, -3 / 8, 0, 0⟩, ⟨1, 0, 0, -2, 0⟩,
      some ⟨1 / 2, 1 / 2, 0, 0, 0⟩⟩
  else ⟨⟨66 / 107, 0, 0, -34 / 107, 0⟩, ⟨153 / 256, 0, 0, -3 / 8, 0⟩, ⟨1, 0, -2, 0, 0⟩,
      some ⟨1 / 2, 1 / 2, 0, 0, 0⟩⟩

def capPieces : List Piece :=
  [vPiece 1 0 0 0 none, vPiece 0 1 0 0 none, vPiece 1 1 0 0 none, vPiece 1 1 1 0 none,
    wPiece false, wPiece true, vPiece 1 0 1 0 (some ⟨0, 1, 2, 1, 0⟩),
    vPiece 0 1 1 0 (some ⟨0, 2, 1, 1, 0⟩)]

theorem VCap_eq_pieces (t : Fin 4 → ℝ) :
    VCap (t 0) (t 1) (t 2) =
      max (max (max ((capPieces[0]).val t) ((capPieces[1]).val t))
          (max ((capPieces[2]).val t) ((capPieces[3]).val t)))
        (max (max ((capPieces[4]).val t) ((capPieces[5]).val t))
          (max ((capPieces[6]).val t) ((capPieces[7]).val t))) := by
  have hv : ∀ c0 c1 c2 c3 : ℚ, (vPiece c0 c1 c2 c3 none).val t =
      vCap (c0 * t 0 + c1 * t 1 + c2 * t 2 + c3 * t 3) := fun c0 c1 c2 c3 => by
    rw [← vPiece_min c0 c1 c2 c3 none t]; rfl
  have hg : ∀ (c0 c1 c2 c3 : ℚ) (G : A4), (vPiece c0 c1 c2 c3 (some G)).val t =
      psiCap (vCap (c0 * t 0 + c1 * t 1 + c2 * t 2 + c3 * t 3)) (G.ev t) :=
    fun c0 c1 c2 c3 G => by rw [← vPiece_min c0 c1 c2 c3 (some G) t]; rfl
  simp only [capPieces, List.getElem_cons_zero, List.getElem_cons_succ]
  rw [hv, hv, hv, hv, hg, hg]
  simp only [VCap, wCap, wPiece, Piece.val, A4.ev, if_false, if_true, Bool.false_eq_true]
  push_cast
  simp only [one_mul, zero_mul, add_zero, zero_add]
  congr 3 <;> (try congr 2) <;> ring_nf

end Goldbach1745928.V7.Upper.Num
