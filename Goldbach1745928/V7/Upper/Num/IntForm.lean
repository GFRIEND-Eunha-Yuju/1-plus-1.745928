import Goldbach1745928.V7.Upper.Num.Aff

/-! # Integer forms of the affine box checks (fast kernel evaluation)

Box corners are integers over `2^30`, affine coefficients integers over `M = 1068288000`
(the LCD of the cap lines times `1000`), constants integers over `M · 2^30`.
`Z4.toA4`, `Bz.toBx` are the rational forms; `Z4.lowZ_eq`: `lowZ = M · 2^30 · low`. -/

namespace Goldbach1745928.V7.Upper.Num

def Mq : ℚ := 1068288000
def Sq : ℚ := 2 ^ 30

structure Z4 where
  k : ℤ
  x0 : ℤ
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  deriving DecidableEq, Repr

structure Bz where
  l0 : ℤ
  l1 : ℤ
  l2 : ℤ
  l3 : ℤ
  h0 : ℤ
  h1 : ℤ
  h2 : ℤ
  h3 : ℤ
  deriving DecidableEq, Repr

namespace Z4

def toA4 (a : Z4) : A4 := ⟨a.k / (Mq * Sq), a.x0 / Mq, a.x1 / Mq, a.x2 / Mq, a.x3 / Mq⟩

def sub (a b : Z4) : Z4 := ⟨a.k - b.k, a.x0 - b.x0, a.x1 - b.x1, a.x2 - b.x2, a.x3 - b.x3⟩

def mloZ (c l h : ℤ) : ℤ := if 0 ≤ c then c * l else c * h

def lowZ (a : Z4) (b : Bz) : ℤ :=
  a.k + mloZ a.x0 b.l0 b.h0 + mloZ a.x1 b.l1 b.h1 + mloZ a.x2 b.l2 b.h2 + mloZ a.x3 b.l3 b.h3

end Z4

def Bz.toBx (b : Bz) : Bx :=
  ⟨b.l0 / Sq, b.l1 / Sq, b.l2 / Sq, b.l3 / Sq, b.h0 / Sq, b.h1 / Sq, b.h2 / Sq, b.h3 / Sq⟩

theorem Mq_pos : (0 : ℚ) < Mq := by norm_num [Mq]
theorem Sq_pos : (0 : ℚ) < Sq := by norm_num [Sq]

theorem mlo_scale (c l h : ℤ) :
    A4.mlo ((c : ℚ) / Mq) ((l : ℚ) / Sq) ((h : ℚ) / Sq) = (Z4.mloZ c l h : ℚ) / (Mq * Sq) := by
  have hM := Mq_pos; have hS := Sq_pos
  unfold A4.mlo Z4.mloZ
  by_cases hc : 0 ≤ c
  · have : (0 : ℚ) ≤ c / Mq := div_nonneg (by exact_mod_cast hc) hM.le
    rw [if_pos this, if_pos hc]; push_cast; field_simp
  · have : ¬ (0 : ℚ) ≤ c / Mq := by
      rw [not_le]; exact div_neg_of_neg_of_pos (by exact_mod_cast not_le.mp hc) hM
    rw [if_neg this, if_neg hc]; push_cast; field_simp

theorem Z4.lowZ_eq (a : Z4) (b : Bz) : (a.lowZ b : ℚ) / (Mq * Sq) = a.toA4.low b.toBx := by
  simp only [Z4.lowZ, A4.low, Z4.toA4, Bz.toBx, mlo_scale]; push_cast; ring

theorem Z4.sub_toA4 (a b : Z4) : (a.sub b).toA4 = a.toA4.sub b.toA4 := by
  simp only [Z4.sub, Z4.toA4, A4.sub, A4.mk.injEq]; push_cast; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem Z4.nonneg_iff (a : Z4) (b : Bz) : 0 ≤ a.lowZ b ↔ 0 ≤ a.toA4.low b.toBx := by
  rw [← Z4.lowZ_eq]
  constructor
  · intro h; exact div_nonneg (by exact_mod_cast h) (mul_pos Mq_pos Sq_pos).le
  · intro h
    have := (div_nonneg_iff.mp h)
    rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact_mod_cast h1
    · exact absurd h2 (not_le.mpr (mul_pos Mq_pos Sq_pos))

theorem Z4.pos_iff (a : Z4) (b : Bz) : 0 < a.lowZ b ↔ 0 < a.toA4.low b.toBx := by
  rw [← Z4.lowZ_eq]
  constructor
  · intro h; exact div_pos (by exact_mod_cast h) (mul_pos Mq_pos Sq_pos)
  · intro h
    by_contra h'
    have : (a.lowZ b : ℚ) ≤ 0 := by exact_mod_cast not_lt.mp h'
    have := div_nonpos_of_nonpos_of_nonneg this (mul_pos Mq_pos Sq_pos).le
    linarith

end Goldbach1745928.V7.Upper.Num
