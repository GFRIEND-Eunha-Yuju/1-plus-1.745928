import Goldbach1745928.V7.Upper.Num.G4CheckZ

/-! # Split trees of `G₄` leaves

A `G4Tree` over a root box `R : Bz` is a k-d tree: `split i v lo hi` cuts the region at
`tᵢ = v / 2^30` (clamped into the region), `leaf d` certifies the whole current region with
the leaf data `d`, `empty` drops it. `chk R T = some q` iff all leaves pass `okZ`; then `q` is
the sum of the floored leaf values `⌊valQ · 10^18⌋`. The leaf cells are pairwise disjoint open
cells inside the root (`leaves_pairwise`, `leaves_sub`), for every tree. -/

namespace Goldbach1745928.V7.Upper.Num

open Set

inductive G4Tree
  | empty
  | leaf (d : G4LeafZ)
  | split (i : Fin 4) (v : ℤ) (lo hi : G4Tree)

namespace Bz

def lo (B : Bz) : Fin 4 → ℤ := ![B.l0, B.l1, B.l2, B.l3]
def hi (B : Bz) : Fin 4 → ℤ := ![B.h0, B.h1, B.h2, B.h3]

def ofFun (lo hi : Fin 4 → ℤ) : Bz := ⟨lo 0, lo 1, lo 2, lo 3, hi 0, hi 1, hi 2, hi 3⟩

def setH (B : Bz) (i : Fin 4) (v : ℤ) : Bz :=
  ofFun B.lo (fun j => if j = i then min (B.hi j) v else B.hi j)

def setL (B : Bz) (i : Fin 4) (v : ℤ) : Bz :=
  ofFun (fun j => if j = i then max (B.lo j) v else B.lo j) B.hi

theorem lo_ofFun (l h : Fin 4 → ℤ) : (ofFun l h).lo = l := by
  funext j; fin_cases j <;> rfl

theorem hi_ofFun (l h : Fin 4 → ℤ) : (ofFun l h).hi = h := by
  funext j; fin_cases j <;> rfl

theorem loR_toBx (B : Bz) (j : Fin 4) : B.toBx.loR j = (B.lo j : ℝ) / 2 ^ 30 := by
  fin_cases j <;> simp [Bz.toBx, Bx.loR, lo, Sq]

theorem hiR_toBx (B : Bz) (j : Fin 4) : B.toBx.hiR j = (B.hi j : ℝ) / 2 ^ 30 := by
  fin_cases j <;> simp [Bz.toBx, Bx.hiR, hi, Sq]

theorem mem_cell {B : Bz} {t : Fin 4 → ℝ} :
    t ∈ B.toBx.cell ↔ ∀ j, (B.lo j : ℝ) / 2 ^ 30 < t j ∧ t j < (B.hi j : ℝ) / 2 ^ 30 := by
  simp only [Bx.cell, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ioo, loR_toBx, hiR_toBx]

theorem cell_setH_sub (B : Bz) (i : Fin 4) (v : ℤ) : (B.setH i v).toBx.cell ⊆ B.toBx.cell := by
  intro t ht
  rw [mem_cell] at ht ⊢
  intro j
  obtain ⟨h1, h2⟩ := ht j
  rw [setH, lo_ofFun] at h1
  rw [setH, hi_ofFun] at h2
  refine ⟨h1, lt_of_lt_of_le h2 ?_⟩
  split_ifs
  · gcongr; exact_mod_cast min_le_left _ _
  · exact le_rfl

theorem cell_setL_sub (B : Bz) (i : Fin 4) (v : ℤ) : (B.setL i v).toBx.cell ⊆ B.toBx.cell := by
  intro t ht
  rw [mem_cell] at ht ⊢
  intro j
  obtain ⟨h1, h2⟩ := ht j
  rw [setL, lo_ofFun] at h1
  rw [setL, hi_ofFun] at h2
  refine ⟨lt_of_le_of_lt ?_ h1, h2⟩
  split_ifs
  · gcongr; exact_mod_cast le_max_left _ _
  · exact le_rfl

theorem disjoint_setH_setL (B C : Bz) (i : Fin 4) (v : ℤ) :
    Disjoint (B.setH i v).toBx.cell (C.setL i v).toBx.cell := by
  rw [Set.disjoint_left]
  intro t h1 h2
  rw [mem_cell] at h1 h2
  have a := (h1 i).2
  have b := (h2 i).1
  rw [setH, hi_ofFun, if_pos rfl] at a
  rw [setL, lo_ofFun, if_pos rfl] at b
  have c1 : ((min (B.hi i) v : ℤ) : ℝ) ≤ v := by exact_mod_cast min_le_right _ _
  have c2 : (v : ℝ) ≤ ((max (C.lo i) v : ℤ) : ℝ) := by exact_mod_cast le_max_right _ _
  have : ((min (B.hi i) v : ℤ) : ℝ) / 2 ^ 30 ≤ ((max (C.lo i) v : ℤ) : ℝ) / 2 ^ 30 := by
    exact div_le_div_of_nonneg_right (c1.trans c2) (by positivity)
  linarith

end Bz

/-- The floored certified value of one leaf, in units of `10^-18`. -/
def leafVal (B : Bz) (d : G4LeafZ) : ℤ := ⌊G4Leaf.valQ B.toBx d.toLeaf * 10 ^ 18⌋

namespace G4Tree

def chk : Bz → G4Tree → Option ℤ
  | _, empty => some 0
  | B, leaf d => if d.okZ B then some (leafVal B d) else none
  | B, split i v lo hi =>
    match chk (B.setH i v) lo, chk (B.setL i v) hi with
    | some a, some b => some (a + b)
    | _, _ => none

def leaves : Bz → G4Tree → List (Bz × G4LeafZ)
  | _, empty => []
  | B, leaf d => [(B, d)]
  | B, split i v lo hi => leaves (B.setH i v) lo ++ leaves (B.setL i v) hi

theorem chk_split {B : Bz} {i : Fin 4} {v : ℤ} {lo hi : G4Tree} {a b : ℤ}
    (ha : chk (B.setH i v) lo = some a) (hb : chk (B.setL i v) hi = some b) :
    chk B (split i v lo hi) = some (a + b) := by
  simp [chk, ha, hb]

theorem chk_split_of {B B1 B2 : Bz} {i : Fin 4} {v : ℤ} {lo hi : G4Tree} {a b : ℤ}
    (e1 : B.setH i v = B1) (e2 : B.setL i v = B2)
    (ha : chk B1 lo = some a) (hb : chk B2 hi = some b) :
    chk B (split i v lo hi) = some (a + b) := by
  subst e1 e2; exact chk_split ha hb

theorem leaves_sub (B : Bz) (T : G4Tree) :
    ∀ x ∈ leaves B T, x.1.toBx.cell ⊆ B.toBx.cell := by
  induction T generalizing B with
  | empty => simp [leaves]
  | leaf d => simp [leaves]
  | split i v lo hi ihl ihh =>
    intro x hx
    simp only [leaves, List.mem_append] at hx
    rcases hx with hx | hx
    · exact (ihl _ x hx).trans (Bz.cell_setH_sub B i v)
    · exact (ihh _ x hx).trans (Bz.cell_setL_sub B i v)

theorem leaves_pairwise (B : Bz) (T : G4Tree) :
    (leaves B T).Pairwise (fun x y => Disjoint x.1.toBx.cell y.1.toBx.cell) := by
  induction T generalizing B with
  | empty => simp [leaves]
  | leaf d => simp [leaves]
  | split i v lo hi ihl ihh =>
    simp only [leaves]
    refine List.pairwise_append.2 ⟨ihl _, ihh _, fun x hx y hy => ?_⟩
    exact (Bz.disjoint_setH_setL B B i v).mono (leaves_sub _ lo x hx) (leaves_sub _ hi y hy)

theorem chk_sound (B : Bz) (T : G4Tree) {q : ℤ} (h : chk B T = some q) :
    (∀ x ∈ leaves B T, x.2.okZ x.1 = true) ∧
      q = ((leaves B T).map fun x => leafVal x.1 x.2).sum := by
  induction T generalizing B q with
  | empty => simp only [chk, Option.some.injEq] at h; simp [leaves, ← h]
  | leaf d =>
    simp only [chk] at h
    split_ifs at h with hok
    simp only [Option.some.injEq] at h
    simp [leaves, hok, h]
  | split i v lo hi ihl ihh =>
    simp only [chk] at h
    split at h
    · rename_i a b ha hb
      simp only [Option.some.injEq] at h
      obtain ⟨h1, e1⟩ := ihl _ ha
      obtain ⟨h2, e2⟩ := ihh _ hb
      refine ⟨fun x hx => ?_, ?_⟩
      · simp only [leaves, List.mem_append] at hx
        exact hx.elim (h1 x) (h2 x)
      · simp [leaves, ← h, e1, e2]
    · simp at h

end G4Tree

end Goldbach1745928.V7.Upper.Num
