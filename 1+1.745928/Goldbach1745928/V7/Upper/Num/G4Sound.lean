import Goldbach1745928.V7.Upper.Num.G4CheckZ
import Goldbach1745928.V7.Upper.BoxDefs

/-! # Soundness of the `G₄` leaf checks: validity of the cell -/

namespace Goldbach1745928.V7.Upper.Num

open Set Finset

theorem val_le_VCap {k : ℕ} {p : Piece} (hp : capPieces[k]? = some p) (t : Fin 4 → ℝ) :
    p.val t ≤ VCap (t 0) (t 1) (t 2) := by
  rw [VCap_eq_pieces]
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | k <;>
    simp only [capPieces, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
      List.getElem?_nil, reduceCtorEq] at hp <;>
    subst hp <;>
    simp only [capPieces, List.getElem_cons_zero, List.getElem_cons_succ, le_sup_iff, le_refl,
      true_or, or_true]

theorem VCap_le_of_all {l : A4} {B : Bx} (h : capPieces.all (fun p => p.upOK l B) = true)
    {t : Fin 4 → ℝ} (ht : B.Mem t) : VCap (t 0) (t 1) (t 2) ≤ l.ev t := by
  rw [List.all_eq_true] at h
  have H : ∀ p ∈ capPieces, p.val t ≤ l.ev t := fun p hp => Piece.upOK_sound (h p hp) ht
  rw [VCap_eq_pieces]
  exact max_le (max_le (max_le (H _ (List.getElem_mem _)) (H _ (List.getElem_mem _)))
    (max_le (H _ (List.getElem_mem _)) (H _ (List.getElem_mem _))))
    (max_le (max_le (H _ (List.getElem_mem _)) (H _ (List.getElem_mem _)))
    (max_le (H _ (List.getElem_mem _)) (H _ (List.getElem_mem _))))

theorem Bx.mem_of_Icc {B : Bx} {t : Fin 4 → ℝ} (ht : t ∈ Set.Icc B.loR B.hiR) : B.Mem t := by
  obtain ⟨h1, h2⟩ := ht
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2; have a3 := h1 3
  have b0 := h2 0; have b1 := h2 1; have b2 := h2 2; have b3 := h2 3
  simp only [Bx.loR, Bx.hiR] at a0 a1 a2 a3 b0 b1 b2 b3
  exact ⟨a0, b0, a1, b1, a2, b2, a3, b3⟩

namespace G4Leaf

/-- The `four_endpoint.py` cell described by a leaf. -/
def fbox (B : Bx) (d : G4Leaf) : FourthBox :=
  ⟨B.loR, B.hiR, Finset.univ.filter (fun i => d.inI i = true), mq⟩

theorem sum_I (d : G4Leaf) (t : Fin 4 → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i => d.inI i = true), t i =
      (ind d.i0 : ℝ) * t 0 + (ind d.i1 : ℝ) * t 1 + (ind d.i2 : ℝ) * t 2 + ((1 : ℚ) : ℝ) * t 3 := by
  rw [Finset.sum_filter, Fin.sum_univ_four]
  rcases d with ⟨i0, i1, i2⟩
  cases i0 <;> cases i1 <;> cases i2 <;> simp [ind, inI]

theorem E_ev (d : G4Leaf) (j : Fin 4) (hj : j ≠ 3) (t : Fin 4 → ℝ) :
    (d.E j).ev t = (∑ i ∈ Finset.univ.filter (fun i => d.inI i = true), t i) +
      (∑ i ∈ Finset.univ.filter
        (fun i => i < j ∧ i ∉ Finset.univ.filter (fun i => d.inI i = true)), t i) + 2 * t j := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_filter, Fin.sum_univ_four, Finset.sum_filter, Fin.sum_univ_four]
  rcases d with ⟨i0, i1, i2⟩
  fin_cases j
  all_goals (try exact absurd rfl hj)
  all_goals (cases i0 <;> cases i1 <;> cases i2)
  all_goals (simp +decide [ind, inI, E, A4.ev]; try ring)

theorem three_mem (d : G4Leaf) : (3 : Fin 4) ∈ Finset.univ.filter (fun i => d.inI i = true) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩

theorem vCap_sI (d : G4Leaf) (t : Fin 4 → ℝ) :
    (vPiece (ind d.i0) (ind d.i1) (ind d.i2) 1 none).val t =
      vCap (∑ i ∈ Finset.univ.filter (fun i => d.inI i = true), t i) := by
  rw [sum_I, ← vPiece_min]; rfl

theorem vP_val (d : G4Leaf) (t : Fin 4 → ℝ) :
    min (min (d.vP.a.ev t) (d.vP.b.ev t)) (d.vP.c.ev t) =
      vCap (∑ i ∈ Finset.univ.filter (fun i => d.inI i = true), t i) := by
  rw [← vCap_sI]; rfl

theorem mq_pos : (0 : ℝ) < (mq : ℝ) := by
  have : (0 : ℚ) < mq := by norm_num [mq]
  exact_mod_cast this

theorem validB_sound {B : Bx} {d : G4Leaf} (h : validB B d = true) : (fbox B d).Valid := by
  unfold validB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h12⟩, ha⟩, hb⟩, hc⟩, h15⟩ := h
  have c1 : (0 : ℝ) < B.l3 := by exact_mod_cast h1
  have c2 : (B.l0 : ℝ) < B.h0 := by exact_mod_cast h2
  have c3 : (B.l1 : ℝ) < B.h1 := by exact_mod_cast h3
  have c4 : (B.l2 : ℝ) < B.h2 := by exact_mod_cast h4
  have c5 : (B.l3 : ℝ) < B.h3 := by exact_mod_cast h5
  have c6 : (B.h3 : ℝ) ≤ B.l2 := by exact_mod_cast h6
  have c7 : (B.h2 : ℝ) ≤ B.l1 := by exact_mod_cast h7
  have c8 : (B.h1 : ℝ) ≤ B.l0 := by exact_mod_cast h8
  have c9 : (B.h0 : ℝ) ≤ 25 / 128 := by
    have : ((B.h0 : ℚ) : ℝ) ≤ ((25 / 128 : ℚ) : ℝ) := Rat.cast_le.mpr h9
    push_cast at this; exact this
  refine ⟨three_mem d, c1, fun i => ?_, c6, c7, c8,
    by simpa [μU, fbox, Bx.hiR] using c9, mq_pos, fun t ht => ?_⟩
  · fin_cases i <;> simpa [fbox, Bx.loR, Bx.hiR]
  have hm := Bx.mem_of_Icc ht
  have ht0 : t 0 ≤ μU := by have := hm.2.1; simp only [μU]; linarith
  have hT : T3Cap (t 0) (t 1) (t 2) = VCap (t 0) (t 1) (t 2) := by simp [T3Cap, ht0]
  have hvc := vP_val d t
  have ea := VCap_le_of_all ha hm
  have eb := VCap_le_of_all hb hm
  have ec := VCap_le_of_all hc hm
  simp only [A4.ev_sub, A4.ev_cst] at ea eb ec
  have hup : VCap (t 0) (t 1) (t 2) + mq ≤
      vCap (∑ i ∈ Finset.univ.filter (fun i => d.inI i = true), t i) := by
    rw [← hvc]
    exact le_min (le_min (by linarith) (by linarith)) (by linarith)
  simp only [fbox]
  refine ⟨?_, by rw [hT]; exact hup, fun j hj => ?_⟩
  · rw [hT]
    revert h12
    cases hp : capPieces[d.kL]? with
    | none => simp
    | some p =>
      intro h12
      have := Piece.lowOK_sound h12 hm
      have e : DM.ev t = (mq : ℝ) + t 0 + t 1 + 3 * t 2 := by
        simp only [DM, A4.ev]; push_cast; ring
      have := this.trans (val_le_VCap hp t)
      linarith
  · have hj3 : j ≠ 3 := by rintro rfl; exact hj (three_mem d)
    have hjI : d.inI j = false := by simpa [Finset.mem_filter] using hj
    have hj' : j ∈ [0, 1, 2] := by fin_cases j <;> simp_all
    have := List.all_eq_true.mp h15 j hj'
    rw [hjI, Bool.false_or] at this
    have h' := Piece.lowOK_sound this hm
    have hval : d.vP.val t = min (min (d.vP.a.ev t) (d.vP.b.ev t)) (d.vP.c.ev t) := rfl
    rw [hval, hvc, A4.ev_sub, A4.ev_cst, E_ev d j hj3] at h'
    push_cast at h'
    rw [sub_neg_eq_add] at h'
    exact h'

end G4Leaf

end Goldbach1745928.V7.Upper.Num
