import Goldbach1745928.V7.Sieve.ProfTable

/-! # Complete binary trees of table rows (logarithmic kernel lookups)

`RT.get d T k` walks `d` levels; for a tree of shape `d` it agrees with `List.getD` on the
in-order leaf list `T.flat` (`RT.get_eq`). -/

namespace Goldbach1745928.V7.Upper.Num

open Sieve

inductive RT where
  | leaf (r : PRow)
  | node (l r : RT)

namespace RT

def get : RT → ℕ → ℕ → PRow
  | leaf r, _, _ => r
  | node l r, d + 1, k => if k < 2 ^ d then l.get d k else r.get d (k - 2 ^ d)
  | node _ _, 0, _ => PRow.zero

def shaped : RT → ℕ → Bool
  | leaf _, 0 => true
  | node l r, d + 1 => l.shaped d && r.shaped d
  | _, _ => false

def flat : RT → List PRow
  | leaf r => [r]
  | node l r => l.flat ++ r.flat

theorem length_flat : ∀ (T : RT) (d : ℕ), T.shaped d = true → T.flat.length = 2 ^ d
  | leaf _, 0, _ => rfl
  | node l r, d + 1, h => by
    simp only [shaped, Bool.and_eq_true] at h
    simp only [flat, List.length_append, length_flat l d h.1, length_flat r d h.2, pow_succ]
    ring
  | leaf _, _ + 1, h => by simp [shaped] at h
  | node _ _, 0, h => by simp [shaped] at h

theorem get_eq : ∀ (T : RT) (d k : ℕ), T.shaped d = true → k < 2 ^ d →
    T.get d k = T.flat.getD k PRow.zero
  | leaf r, 0, k, _, hk => by
    have : k = 0 := by simpa using hk
    subst this; rfl
  | node l r, d + 1, k, h, hk => by
    simp only [shaped, Bool.and_eq_true] at h
    have hl := length_flat l d h.1
    simp only [get, flat]
    split_ifs with hkd
    · rw [get_eq l d k h.1 hkd, List.getD_append _ _ _ _ (by rw [hl]; exact hkd)]
    · have hk' : k - 2 ^ d < 2 ^ d := by rw [pow_succ] at hk; omega
      rw [get_eq r d (k - 2 ^ d) h.2 hk', List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl]
  | leaf _, _ + 1, _, h, _ => by simp [shaped] at h
  | node _ _, 0, _, h, _ => by simp [shaped] at h

end RT

end Goldbach1745928.V7.Upper.Num
