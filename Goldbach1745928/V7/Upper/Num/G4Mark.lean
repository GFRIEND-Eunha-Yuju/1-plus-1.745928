import Goldbach1745928.V7.Upper.Num.G4Tree
import Goldbach1745928.V7.Upper.Num.G4Sound
import Goldbach1745928.V7.Upper.Num.G4Int
import Goldbach1745928.V7.Upper.BoxLimit6
import Goldbach1745928.V7.Upper.BoxFour

/-! # The fourth mark of a list of disjoint valid cells, and the gain of a checked tree

`FourthMark.ofBoxes bs`: `C₄ = ⋃ cells`, `T₄ = v(s_I)` of the cell containing `t`.
`ofBoxes_valid`, `ofBoxes_boxed` for pairwise disjoint valid cells, and
`tree_gain`: a checked `G4Tree` gives a valid boxed fourth mark with
`4 q / 10^18 ≤ G4Gain vF g`. -/

namespace Goldbach1745928.V7.Upper

open Set MeasureTheory

noncomputable def FourthMark.ofBoxes (bs : List FourthBox) : FourthMark where
  C := ⋃ b ∈ bs, b.cell
  T4 t := by
    classical
    exact if h : ∃ b ∈ bs, t ∈ b.cell then vCap (∑ i ∈ (Classical.choose h).I, t i) else 0

section

variable {bs : List FourthBox} (hp : bs.Pairwise (fun b b' => Disjoint b.cell b'.cell))

include hp in
theorem ofBoxes_T4 {b : FourthBox} (hb : b ∈ bs) {t : Fin 4 → ℝ} (ht : t ∈ b.cell) :
    (FourthMark.ofBoxes bs).T4 t = vCap (∑ i ∈ b.I, t i) := by
  classical
  have h : ∃ b ∈ bs, t ∈ b.cell := ⟨b, hb, ht⟩
  simp only [FourthMark.ofBoxes, dif_pos h]
  obtain ⟨hb', ht'⟩ := Classical.choose_spec h
  by_contra hne
  have hne' : Classical.choose h ≠ b := fun e => hne (by rw [e])
  have hsymm : Std.Symm (fun b b' : FourthBox => Disjoint b.cell b'.cell) := ⟨fun _ _ h => h.symm⟩
  have hd := hp.forall hb' hb hne'
  exact Set.disjoint_left.1 hd ht' ht

theorem mem_ofBoxes_C {t : Fin 4 → ℝ} :
    t ∈ (FourthMark.ofBoxes bs).C ↔ ∃ b ∈ bs, t ∈ b.cell := by
  simp [FourthMark.ofBoxes]

include hp in
theorem ofBoxes_valid (hv : ∀ b ∈ bs, b.Valid) : (FourthMark.ofBoxes bs).Valid := by
  have get : ∀ t ∈ (FourthMark.ofBoxes bs).C, ∃ b ∈ bs, t ∈ b.cell ∧ b.Valid ∧
      (FourthMark.ofBoxes bs).T4 t = vCap (∑ i ∈ b.I, t i) := fun t ht => by
    obtain ⟨b, hb, htb⟩ := mem_ofBoxes_C.1 ht
    exact ⟨b, hb, htb, hv b hb, ofBoxes_T4 hp hb htb⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact MeasurableSet.biUnion bs.finite_toSet.countable fun b _ => b.measurableSet_cell
  · intro t ht
    obtain ⟨b, -, htb, hbv, -⟩ := get t ht
    obtain ⟨-, h0, -, h32, h21, h10, hμ, -⟩ := hbv
    have c0 := htb 0 trivial; have c1 := htb 1 trivial; have c2 := htb 2 trivial
    have c3 := htb 3 trivial
    simp only [Set.mem_Ioo] at c0 c1 c2 c3
    refine ⟨by linarith [c3.1], by linarith, by linarith, by linarith, by linarith⟩
  · intro t ht
    obtain ⟨b, -, htb, hbv, -⟩ := get t ht
    obtain ⟨h0, h4, -⟩ := FourthBox.Valid.facts hbv (FourthBox.cell_subset_Icc _ htb)
    linarith
  · intro t ht
    obtain ⟨b, -, htb, hbv, hT⟩ := get t ht
    obtain ⟨h0, -, h2, -⟩ := FourthBox.Valid.facts hbv (FourthBox.cell_subset_Icc _ htb)
    rw [hT]; linarith
  · intro t ht
    obtain ⟨b, -, htb, hbv, hT⟩ := get t ht
    obtain ⟨hI, -, -, -, -, -, -, hm0, hall⟩ := hbv
    obtain ⟨-, -, hj⟩ := hall t (FourthBox.cell_subset_Icc _ htb)
    exact ⟨b.I, hI, hT.le, fun j hj' => by rw [hT]; linarith [hj j hj']⟩

include hp in
theorem ofBoxes_boxed (hv : ∀ b ∈ bs, b.Valid) : (FourthMark.ofBoxes bs).Boxed :=
  ⟨bs, hv, hp, rfl, fun _ hb _ ht => ofBoxes_T4 hp hb ht⟩

end

theorem setIntegral_list_cells (l : List FourthBox) {φ : (Fin 4 → ℝ) → ℝ}
    (hp : l.Pairwise (fun b b' => Disjoint b.cell b'.cell))
    (hi : ∀ b ∈ l, IntegrableOn φ b.cell) :
    IntegrableOn φ (⋃ b ∈ l, b.cell) ∧
      ∫ t in ⋃ b ∈ l, b.cell, φ t = (l.map fun b => ∫ t in b.cell, φ t).sum := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.pairwise_cons] at hp
    obtain ⟨hI, hE⟩ := ih hp.2 fun b' hb' => hi b' (by simp [hb'])
    have e : (⋃ b' ∈ b :: l, b'.cell) = b.cell ∪ ⋃ b' ∈ l, b'.cell := by
      ext t; simp
    have hd : Disjoint b.cell (⋃ b' ∈ l, b'.cell) := by
      rw [Set.disjoint_iUnion₂_right]; exact fun b' hb' => hp.1 b' hb'
    have hb := hi b (by simp)
    rw [e, integrableOn_union]
    refine ⟨⟨hb, hI⟩, ?_⟩
    rw [setIntegral_union hd
      (MeasurableSet.biUnion l.finite_toSet.countable fun b _ => b.measurableSet_cell) hb hI, hE]
    simp

end Goldbach1745928.V7.Upper

namespace Goldbach1745928.V7.Upper.Num

open Set MeasureTheory Sieve

/-- The cells of a checked tree. -/
def treeBoxes (R : Bz) (T : G4Tree) : List FourthBox :=
  (G4Tree.leaves R T).map fun x => G4Leaf.fbox x.1.toBx x.2.toLeaf

theorem fbox_cell (B : Bx) (d : G4Leaf) : (G4Leaf.fbox B d).cell = B.cell := rfl


theorem fbox_integral {B : Bx} {d : G4Leaf} (hok : G4Leaf.okQ B d = true) {g : FourthMark}
    (hT4 : ∀ t ∈ (G4Leaf.fbox B d).cell, vCap (∑ i ∈ (G4Leaf.fbox B d).I, t i) ≤ g.T4 t)
    (hint : IntegrableOn (G4int vF g) (G4Leaf.fbox B d).cell) :
    ((G4Leaf.valQ B d : ℚ) : ℝ) ≤ ∫ t in (G4Leaf.fbox B d).cell, G4int vF g t := by
  rw [fbox_cell] at hT4 hint ⊢
  exact G4Leaf.leaf_integral hok hT4 hint

theorem floor_div_le (v : ℚ) : ((⌊v * 10 ^ 18⌋ : ℤ) : ℝ) * (10 ^ 18)⁻¹ ≤ ((v : ℚ) : ℝ) := by
  have hf : ((⌊v * 10 ^ 18⌋ : ℤ) : ℚ) ≤ v * 10 ^ 18 := Int.floor_le _
  have hf' : ((⌊v * 10 ^ 18⌋ : ℤ) : ℝ) ≤ (v : ℝ) * 10 ^ 18 := by exact_mod_cast hf
  rw [← div_eq_mul_inv, div_le_iff₀ (by norm_num)]; exact hf'

theorem leafVal_le (B : Bz) (d : G4LeafZ) :
    ((leafVal B d : ℤ) : ℝ) * (10 ^ 18)⁻¹ ≤ ((G4Leaf.valQ B.toBx d.toLeaf : ℚ) : ℝ) :=
  floor_div_le _

/-- **Tree soundness**: a checked tree is a valid boxed fourth mark whose gain is at least
`4 q / 10^18`. -/
theorem tree_gain {R : Bz} {T : G4Tree} {q : ℤ} (h : G4Tree.chk R T = some q) :
    (FourthMark.ofBoxes (treeBoxes R T)).Valid ∧ (FourthMark.ofBoxes (treeBoxes R T)).Boxed ∧
      4 * ((q : ℝ) / 10 ^ 18) ≤ G4Gain vF (FourthMark.ofBoxes (treeBoxes R T)) := by
  obtain ⟨hok, hq⟩ := G4Tree.chk_sound R T h
  set bs := treeBoxes R T
  have hp : bs.Pairwise (fun b b' => Disjoint b.cell b'.cell) :=
    List.pairwise_map.2 (G4Tree.leaves_pairwise R T)
  have hokQ : ∀ x ∈ G4Tree.leaves R T, G4Leaf.okQ x.1.toBx x.2.toLeaf = true :=
    fun x hx => G4LeafZ.okZ_sound (hok x hx)
  have hv : ∀ b ∈ bs, b.Valid := by
    intro b hb
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
    exact G4Leaf.validB_sound (G4Leaf.okQ_parts (hokQ x hx)).1
  set g := FourthMark.ofBoxes bs
  have hg := ofBoxes_valid hp hv
  have hgb := ofBoxes_boxed hp hv
  obtain ⟨h₀, hh₀, ε₀, -, hm⟩ := boxed_margin hgb
  have hm' : ∀ t ∈ g.C, h₀ ≤ t 3 := fun t ht => (hm t ht).1
  have hint : ∀ b ∈ bs, IntegrableOn (G4int vF g) b.cell := by
    intro b hb
    have := integrableOn_G4int sieveProfiles_vF_vf hg hm' hgb hh₀ b.measurableSet_cell
    have hsub : b.cell ⊆ g.C := fun t ht => mem_ofBoxes_C.2 ⟨b, hb, ht⟩
    rwa [Set.inter_eq_left.2 hsub] at this
  obtain ⟨-, hE⟩ := setIntegral_list_cells bs hp hint
  refine ⟨hg, hgb, ?_⟩
  rw [G4Gain_eq]
  change 4 * ((q : ℝ) / 10 ^ 18) ≤ 4 * ∫ t in ⋃ b ∈ bs, b.cell, G4int vF g t
  rw [hE]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [hq, Int.cast_list_sum, div_eq_mul_inv, ← List.sum_map_mul_right, List.map_map]
  change _ ≤ (((G4Tree.leaves R T).map fun x => G4Leaf.fbox x.1.toBx x.2.toLeaf).map _).sum
  rw [List.map_map]
  refine List.sum_le_sum fun x hx => ?_
  have hb : G4Leaf.fbox x.1.toBx x.2.toLeaf ∈ bs := List.mem_map.2 ⟨x, hx, rfl⟩
  have hL : ((G4Leaf.valQ x.1.toBx x.2.toLeaf : ℚ) : ℝ) ≤
      ∫ t in (G4Leaf.fbox x.1.toBx x.2.toLeaf).cell, G4int vF g t :=
    fbox_integral (hokQ x hx) (fun t ht => by
      rw [ofBoxes_T4 hp hb ht]) (hint _ hb)
  show ((leafVal x.1 x.2 : ℤ) : ℝ) * (10 ^ 18)⁻¹ ≤
    ∫ t in (G4Leaf.fbox x.1.toBx x.2.toLeaf).cell, G4int vF g t
  exact (leafVal_le x.1 x.2).trans hL

end Goldbach1745928.V7.Upper.Num
