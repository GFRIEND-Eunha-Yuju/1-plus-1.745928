import Goldbach1745928.V7.Upper.Caps

/-! # Affine forms on boxes in `Fin 4 → ℝ`

`A4` is an affine form `k + x0 t₀ + x1 t₁ + x2 t₂ + x3 t₃` with rational coefficients.
`A4.low a lo hi` is its exact minimum over the box `[lo, hi]` (worst corner), computed in `ℚ`. -/

namespace Goldbach1745928.V7.Upper.Num

open Set

structure A4 where
  k : ℚ
  x0 : ℚ
  x1 : ℚ
  x2 : ℚ
  x3 : ℚ
  deriving DecidableEq, Repr

/-- A box `[lo, hi]` with rational corners (stored coordinatewise). -/
structure Bx where
  l0 : ℚ
  l1 : ℚ
  l2 : ℚ
  l3 : ℚ
  h0 : ℚ
  h1 : ℚ
  h2 : ℚ
  h3 : ℚ
  deriving DecidableEq, Repr

namespace A4

def ev (a : A4) (t : Fin 4 → ℝ) : ℝ :=
  a.k + a.x0 * t 0 + a.x1 * t 1 + a.x2 * t 2 + a.x3 * t 3

def sub (a b : A4) : A4 := ⟨a.k - b.k, a.x0 - b.x0, a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3⟩

def cst (c : ℚ) : A4 := ⟨c, 0, 0, 0, 0⟩

/-- `c * lo` or `c * hi`, whichever is smaller. -/
def mlo (c l h : ℚ) : ℚ := if 0 ≤ c then c * l else c * h

def low (a : A4) (b : Bx) : ℚ :=
  a.k + mlo a.x0 b.l0 b.h0 + mlo a.x1 b.l1 b.h1 + mlo a.x2 b.l2 b.h2 + mlo a.x3 b.l3 b.h3

@[simp] theorem ev_sub (a b : A4) (t : Fin 4 → ℝ) : (a.sub b).ev t = a.ev t - b.ev t := by
  simp only [ev, sub]; push_cast; ring

@[simp] theorem ev_cst (c : ℚ) (t : Fin 4 → ℝ) : (cst c).ev t = c := by
  simp [ev, cst]

end A4

namespace Bx

/-- Membership in the closed box. -/
def Mem (b : Bx) (t : Fin 4 → ℝ) : Prop :=
  (b.l0 : ℝ) ≤ t 0 ∧ t 0 ≤ b.h0 ∧ (b.l1 : ℝ) ≤ t 1 ∧ t 1 ≤ b.h1 ∧
    (b.l2 : ℝ) ≤ t 2 ∧ t 2 ≤ b.h2 ∧ (b.l3 : ℝ) ≤ t 3 ∧ t 3 ≤ b.h3

end Bx

theorem mlo_le {c l h : ℚ} {x : ℝ} (hl : (l : ℝ) ≤ x) (hh : x ≤ h) :
    (A4.mlo c l h : ℝ) ≤ c * x := by
  unfold A4.mlo
  split_ifs with hc
  · push_cast; exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast hc)
  · push_cast
    have : (c : ℝ) < 0 := by exact_mod_cast not_le.mp hc
    nlinarith

theorem A4.low_le (a : A4) {b : Bx} {t : Fin 4 → ℝ} (ht : b.Mem t) :
    (a.low b : ℝ) ≤ a.ev t := by
  obtain ⟨h0, h0', h1, h1', h2, h2', h3, h3'⟩ := ht
  have e0 := mlo_le (c := a.x0) h0 h0'
  have e1 := mlo_le (c := a.x1) h1 h1'
  have e2 := mlo_le (c := a.x2) h2 h2'
  have e3 := mlo_le (c := a.x3) h3 h3'
  simp only [A4.low, A4.ev]; push_cast; linarith

/-- `a ≤ b` on the box if `low (b - a) ≥ 0`. -/
theorem A4.le_of_low {a b : A4} {B : Bx} {t : Fin 4 → ℝ} (ht : B.Mem t)
    (h : 0 ≤ (b.sub a).low B) : a.ev t ≤ b.ev t := by
  have := (b.sub a).low_le ht
  rw [A4.ev_sub] at this
  have h' : (0 : ℝ) ≤ ((b.sub a).low B : ℝ) := by exact_mod_cast h
  linarith

theorem A4.lt_of_low {a b : A4} {B : Bx} {t : Fin 4 → ℝ} (ht : B.Mem t)
    (h : 0 < (b.sub a).low B) : a.ev t < b.ev t := by
  have := (b.sub a).low_le ht
  rw [A4.ev_sub] at this
  have h' : (0 : ℝ) < ((b.sub a).low B : ℝ) := by exact_mod_cast h
  linarith

end Goldbach1745928.V7.Upper.Num
