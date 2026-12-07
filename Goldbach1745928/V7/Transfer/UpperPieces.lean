import Goldbach1745928.V7.Transfer.UpperCert
import Goldbach1745928.V7.Transfer.UpperJoin

/-!
# Upper certificate (A): the list of pieces of a family of mark boxes

`boxPieces`: the pieces of one mark box (even ranks: outer boxes, coefficient `+1`, FL upper
weight; odd ranks: inner boxes, `-1`, FL lower weight); `famPieces`: all pieces of a family.
`sum_boxPieces`, `sum_famPieces`: the piece sum is `markBoxRho` (resp. its sum over boxes).
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-- The pieces of one mark box. -/
noncomputable def boxPieces {r : ℕ} (N : ℕ) (ξ : ℝ) (Dfl : ℕ) (Bm : EBox r) (J : ℕ)
    (Sp Sm : (j : ℕ) → Finset (EBox j)) : List BPiece :=
  (range (J + 1)).toList.flatMap fun j =>
    if Even j then (Sp j).toList.map fun B => ⟨r + j, Bm.append B, 1, flSmallU N ξ Dfl⟩
    else (Sm j).toList.map fun B => ⟨r + j, Bm.append B, -1, flSmall N ξ Dfl⟩

theorem sum_flatMap_toList {α β : Type*} (s : Finset α) (f : α → List β) (g : β → ℝ) :
    ((s.toList.flatMap f).map g).sum = ∑ a ∈ s, ((f a).map g).sum := by
  rw [List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map, ← Finset.sum_map_toList]
  rfl

theorem sum_boxPieces {r : ℕ} (N : ℕ) (ξ : ℝ) (Dfl : ℕ) (eps : ℝ) (Bm : EBox r) (J : ℕ)
    (Sp Sm : (j : ℕ) → Finset (EBox j)) (d : ℕ) :
    ((boxPieces N ξ Dfl Bm J Sp Sm).map fun p => (p.toPiece N eps).coeff N d).sum =
      markBoxRho N ξ Dfl eps Bm J Sp Sm d := by
  unfold boxPieces markBoxRho
  rw [sum_flatMap_toList]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [List.map_map, Finset.sum_map_toList]; rfl
  · rw [List.map_map, Finset.sum_map_toList]; rfl

/-- All pieces of a family of mark boxes. -/
noncomputable def famPieces {r : ℕ} {ι : Type*} (N : ℕ) (ξ : ℝ) (Dfl : ℕ) (s : Finset ι)
    (Bm : ι → EBox r) (J : ℕ) (Sp Sm : ι → (j : ℕ) → Finset (EBox j)) : List BPiece :=
  s.toList.flatMap fun b => boxPieces N ξ Dfl (Bm b) J (Sp b) (Sm b)

theorem sum_famPieces {r : ℕ} {ι : Type*} (N : ℕ) (ξ : ℝ) (Dfl : ℕ) (eps : ℝ) (s : Finset ι)
    (Bm : ι → EBox r) (J : ℕ) (Sp Sm : ι → (j : ℕ) → Finset (EBox j)) (d : ℕ) :
    ((famPieces N ξ Dfl s Bm J Sp Sm).map fun p => (p.toPiece N eps).coeff N d).sum =
      ∑ b ∈ s, markBoxRho N ξ Dfl eps (Bm b) J (Sp b) (Sm b) d := by
  unfold famPieces
  rw [sum_flatMap_toList]
  exact Finset.sum_congr rfl fun b _ => sum_boxPieces N ξ Dfl eps (Bm b) J (Sp b) (Sm b) d

/-- Membership in the piece list. -/
theorem mem_famPieces {r : ℕ} {ι : Type*} {N : ℕ} {ξ : ℝ} {Dfl : ℕ} {s : Finset ι}
    {Bm : ι → EBox r} {J : ℕ} {Sp Sm : ι → (j : ℕ) → Finset (EBox j)} {p : BPiece}
    (hp : p ∈ famPieces N ξ Dfl s Bm J Sp Sm) :
    ∃ b ∈ s, ∃ j ≤ J, ∃ B : EBox j, ((Even j ∧ B ∈ Sp b j) ∨ (¬ Even j ∧ B ∈ Sm b j)) ∧
      p = ⟨r + j, (Bm b).append B, if Even j then 1 else -1,
        if Even j then flSmallU N ξ Dfl else flSmall N ξ Dfl⟩ := by
  unfold famPieces boxPieces at hp
  obtain ⟨b, hb, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨j, hj, hp⟩ := List.mem_flatMap.mp hp
  have hjJ : j ≤ J := by
    have := Finset.mem_range.mp (Finset.mem_toList.mp hj); omega
  refine ⟨b, Finset.mem_toList.mp hb, j, hjJ, ?_⟩
  split_ifs at hp with hev
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hp
    exact ⟨B, Or.inl ⟨hev, Finset.mem_toList.mp hB⟩, by simp [hev]⟩
  · obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hp
    exact ⟨B, Or.inr ⟨hev, Finset.mem_toList.mp hB⟩, by simp [hev]⟩

theorem length_famPieces_le {r : ℕ} {ι : Type*} (N : ℕ) (ξ : ℝ) (Dfl : ℕ) (s : Finset ι)
    (Bm : ι → EBox r) (J : ℕ) (Sp Sm : ι → (j : ℕ) → Finset (EBox j)) (C : ℕ)
    (hC : ∀ b ∈ s, ∀ j ≤ J, (Sp b j).card ≤ C ∧ (Sm b j).card ≤ C) :
    (famPieces N ξ Dfl s Bm J Sp Sm).length ≤ s.card * ((J + 1) * C) := by
  unfold famPieces
  rw [List.length_flatMap]
  have : ∀ b ∈ s.toList, (boxPieces N ξ Dfl (Bm b) J (Sp b) (Sm b)).length ≤ (J + 1) * C := by
    intro b hb
    unfold boxPieces
    rw [List.length_flatMap]
    have h2 : ∀ j ∈ (range (J + 1)).toList, (if Even j then
        (Sp b j).toList.map fun B => (⟨r + j, (Bm b).append B, 1, flSmallU N ξ Dfl⟩ : BPiece)
        else (Sm b j).toList.map fun B => ⟨r + j, (Bm b).append B, -1, flSmall N ξ Dfl⟩).length
        ≤ C := by
      intro j hj
      have hjJ : j ≤ J := by
        have := Finset.mem_range.mp (Finset.mem_toList.mp hj); omega
      have := hC b (Finset.mem_toList.mp hb) j hjJ
      split_ifs <;> simp [this.1, this.2]
    calc _ ≤ ((range (J + 1)).toList.map fun _ => C).sum := List.sum_le_sum (by simpa using h2)
      _ = (J + 1) * C := by simp
  calc _ ≤ (s.toList.map fun _ => (J + 1) * C).sum := List.sum_le_sum (by simpa using this)
    _ = _ := by simp

end Goldbach1745928.V7.Transfer
