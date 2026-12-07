import Goldbach1745928.V7.Weight.Terms

/-!
# Piecewise-affine caps with affine walls (member eunha2)

`PW g` records that `g : (Fin n → ℝ) → ℝ` is measurable, takes at every point the value of one
of finitely many affine pieces `L`, and is continuous off a finite union of nondegenerate affine
walls `W`. Closed under `max`, `min`, `psi`, `psiLt`; gives null frontiers of `{f < g}` and the
`walls` field of `MarkedData`.
-/

namespace Goldbach1745928.V7.Weight

open Finset MeasureTheory
open scoped Classical

noncomputable section

/-- Strict indicator variant `A·1_{A > B}` (differs from `psi` only on the wall `A = B`;
used where the subset rule needs the strict complement square). -/
def psiLt (A B : ℝ) : ℝ := if B < A then A else 0

/-- Affine function `x ↦ ∑ cᵢ xᵢ + d`. -/
structure Aff (n : ℕ) where
  c : Fin n → ℝ
  d : ℝ

namespace Aff

variable {n : ℕ}

def eval (a : Aff n) (x : Fin n → ℝ) : ℝ := ∑ i, a.c i * x i + a.d

/-- `r·a + k`. -/
def lin (a : Aff n) (r k : ℝ) : Aff n := ⟨fun i => r * a.c i, r * a.d + k⟩

def add (a b : Aff n) : Aff n := ⟨fun i => a.c i + b.c i, a.d + b.d⟩

def const (k : ℝ) : Aff n := ⟨0, k⟩

def coord (j : Fin n) : Aff n := ⟨fun i => if i = j then 1 else 0, 0⟩

@[simp] theorem eval_lin (a : Aff n) (r k : ℝ) (x) : (a.lin r k).eval x = r * a.eval x + k := by
  simp only [eval, lin, mul_add, Finset.mul_sum, mul_assoc]
  ring

@[simp] theorem eval_add (a b : Aff n) (x) : (a.add b).eval x = a.eval x + b.eval x := by
  simp only [eval, add, add_mul, Finset.sum_add_distrib]
  ring

@[simp] theorem eval_const (k : ℝ) (x : Fin n → ℝ) : (const k : Aff n).eval x = k := by
  simp [eval, const]

@[simp] theorem eval_coord (j : Fin n) (x : Fin n → ℝ) : (coord j).eval x = x j := by
  simp [eval, coord]

theorem continuous_eval (a : Aff n) : Continuous a.eval := by
  unfold eval
  fun_prop

/-- Nondegenerate wall `{a = b}`: the linear parts differ. -/
def Good (p : Aff n × Aff n) : Prop := ∃ i, p.1.c i ≠ p.2.c i

end Aff

/-- Union of the walls `{a = b}`. -/
def wallSet {n : ℕ} (W : List (Aff n × Aff n)) : Set (Fin n → ℝ) :=
  {x | ∃ p ∈ W, p.1.eval x = p.2.eval x}

theorem isClosed_wallSet {n : ℕ} (W : List (Aff n × Aff n)) : IsClosed (wallSet W) := by
  induction W with
  | nil => simp [wallSet]
  | cons p W ih =>
    have : wallSet (p :: W) = {x | p.1.eval x = p.2.eval x} ∪ wallSet W := by
      ext x; simp [wallSet]
    rw [this]
    exact (isClosed_eq p.1.continuous_eval p.2.continuous_eval).union ih

theorem volume_wallSet {n : ℕ} (W : List (Aff n × Aff n)) (hW : ∀ p ∈ W, Aff.Good p) :
    volume (wallSet W) = 0 := by
  induction W with
  | nil => simp [wallSet]
  | cons p W ih =>
    have : wallSet (p :: W) = {x | p.1.eval x = p.2.eval x} ∪ wallSet W := by
      ext x; simp [wallSet]
    rw [this]
    refine measure_union_null ?_ (ih fun q hq => hW q (List.mem_cons_of_mem _ hq))
    obtain ⟨i, hi⟩ := hW p (List.mem_cons_self ..)
    have hne : (fun j => p.1.c j - p.2.c j) ≠ 0 := fun h => hi (sub_eq_zero.mp (congrFun h i))
    refine measure_mono_null (fun x hx => ?_) (volume_affine_eq_zero _ (p.1.d - p.2.d) hne)
    simp only [Set.mem_ofPred_eq, Aff.eval] at hx ⊢
    simp only [sub_mul, Finset.sum_sub_distrib]
    linarith

/-- Piecewise-affine function with affine walls. -/
structure PW {n : ℕ} (g : (Fin n → ℝ) → ℝ) where
  L : List (Aff n)
  W : List (Aff n × Aff n)
  piece : ∀ x, ∃ a ∈ L, g x = a.eval x
  cont : ∀ x, x ∉ wallSet W → ContinuousAt g x
  meas : Measurable g

namespace PW

variable {n : ℕ}

def ofAff (a : Aff n) : PW a.eval where
  L := [a]
  W := []
  piece _x := ⟨a, List.mem_singleton_self _, rfl⟩
  cont _ _ := a.continuous_eval.continuousAt
  meas := a.continuous_eval.measurable

def congr {f g : (Fin n → ℝ) → ℝ} (hf : PW f) (h : ∀ x, f x = g x) : PW g where
  L := hf.L
  W := hf.W
  piece x := by rw [← h x]; exact hf.piece x
  cont x hx := by
    have : f = g := funext h
    rw [← this]; exact hf.cont x hx
  meas := by
    have : f = g := funext h
    rw [← this]; exact hf.meas

theorem not_mem_left {W W' : List (Aff n × Aff n)} {x} (hx : x ∉ wallSet (W ++ W')) :
    x ∉ wallSet W := fun ⟨p, hp, he⟩ => hx ⟨p, List.mem_append_left _ hp, he⟩

theorem not_mem_right {W W' : List (Aff n × Aff n)} {x} (hx : x ∉ wallSet (W ++ W')) :
    x ∉ wallSet W' := fun ⟨p, hp, he⟩ => hx ⟨p, List.mem_append_right _ hp, he⟩

def max {f g : (Fin n → ℝ) → ℝ} (hf : PW f) (hg : PW g) : PW fun x => Max.max (f x) (g x) where
  L := hf.L ++ hg.L
  W := hf.W ++ hg.W
  piece x := by
    rcases max_choice (f x) (g x) with h | h
    · obtain ⟨a, ha, e⟩ := hf.piece x
      exact ⟨a, List.mem_append_left _ ha, by rw [h]; exact e⟩
    · obtain ⟨a, ha, e⟩ := hg.piece x
      exact ⟨a, List.mem_append_right _ ha, by rw [h]; exact e⟩
  cont x hx := (hf.cont x (not_mem_left hx)).max (hg.cont x (not_mem_right hx))
  meas := hf.meas.max hg.meas

def min {f g : (Fin n → ℝ) → ℝ} (hf : PW f) (hg : PW g) : PW fun x => Min.min (f x) (g x) where
  L := hf.L ++ hg.L
  W := hf.W ++ hg.W
  piece x := by
    rcases min_choice (f x) (g x) with h | h
    · obtain ⟨a, ha, e⟩ := hf.piece x
      exact ⟨a, List.mem_append_left _ ha, by rw [h]; exact e⟩
    · obtain ⟨a, ha, e⟩ := hg.piece x
      exact ⟨a, List.mem_append_right _ ha, by rw [h]; exact e⟩
  cont x hx := (hf.cont x (not_mem_left hx)).min (hg.cont x (not_mem_right hx))
  meas := hf.meas.min hg.meas

/-- Walls of a comparison `f ? g`: walls of both plus all piece coincidences. -/
def cmpWalls {f g : (Fin n → ℝ) → ℝ} (hf : PW f) (hg : PW g) : List (Aff n × Aff n) :=
  hf.W ++ hg.W ++ List.product hf.L hg.L

theorem ne_of_not_mem_cmp {f g : (Fin n → ℝ) → ℝ} (hf : PW f) (hg : PW g) {x}
    (hx : x ∉ wallSet (cmpWalls hf hg)) : f x ≠ g x := by
  intro he
  obtain ⟨a, ha, ea⟩ := hf.piece x
  obtain ⟨b, hb, eb⟩ := hg.piece x
  exact hx ⟨(a, b), List.mem_append_right _ (List.mem_product.mpr ⟨ha, hb⟩), by
    simp only; rw [← ea, ← eb, he]⟩

def ite_le {f g a b : (Fin n → ℝ) → ℝ} (hf : PW f) (hg : PW g) (ha : PW a) (hb : PW b) :
    PW fun x => if f x ≤ g x then a x else b x where
  L := ha.L ++ hb.L
  W := cmpWalls hf hg ++ ha.W ++ hb.W
  piece x := by
    split_ifs
    · obtain ⟨c, hc, e⟩ := ha.piece x
      exact ⟨c, List.mem_append_left _ hc, e⟩
    · obtain ⟨c, hc, e⟩ := hb.piece x
      exact ⟨c, List.mem_append_right _ hc, e⟩
  cont x hx := continuousAt_ite_le
    (hf.cont x (not_mem_left (not_mem_left (not_mem_left (not_mem_left hx)))))
    (hg.cont x (not_mem_right (not_mem_left (not_mem_left (not_mem_left hx)))))
    (ha.cont x (not_mem_right (not_mem_left hx))) (hb.cont x (not_mem_right hx))
    (ne_of_not_mem_cmp hf hg (not_mem_left (not_mem_left hx)))
  meas := Measurable.ite (measurableSet_le hf.meas hg.meas) ha.meas hb.meas

def ite_lt {f g a b : (Fin n → ℝ) → ℝ} (hf : PW f) (hg : PW g) (ha : PW a) (hb : PW b) :
    PW fun x => if f x < g x then a x else b x where
  L := ha.L ++ hb.L
  W := cmpWalls hf hg ++ ha.W ++ hb.W
  piece x := by
    split_ifs
    · obtain ⟨c, hc, e⟩ := ha.piece x
      exact ⟨c, List.mem_append_left _ hc, e⟩
    · obtain ⟨c, hc, e⟩ := hb.piece x
      exact ⟨c, List.mem_append_right _ hc, e⟩
  cont x hx := continuousAt_ite_lt
    (hf.cont x (not_mem_left (not_mem_left (not_mem_left (not_mem_left hx)))))
    (hg.cont x (not_mem_right (not_mem_left (not_mem_left (not_mem_left hx)))))
    (ha.cont x (not_mem_right (not_mem_left hx))) (hb.cont x (not_mem_right hx))
    (ne_of_not_mem_cmp hf hg (not_mem_left (not_mem_left hx)))
  meas := Measurable.ite (measurableSet_lt hf.meas hg.meas) ha.meas hb.meas

/-- Frontier of `{f < g}` lies in the comparison walls. -/
theorem frontier_lt_subset {f g : (Fin n → ℝ) → ℝ} (hf : PW f) (hg : PW g) :
    frontier {x | f x < g x} ⊆ wallSet (cmpWalls hf hg) := by
  intro x hx
  by_contra hw
  have cf := hf.cont x (not_mem_left (not_mem_left hw))
  have cg := hg.cont x (not_mem_right (not_mem_left hw))
  rcases (ne_of_not_mem_cmp hf hg hw).lt_or_gt with h | h
  · exact hx.2 (mem_interior_iff_mem_nhds.mpr (cf.eventually_lt cg h))
  · have hc := mem_closure_iff_frequently.mp hx.1
    exact hc ((cg.eventually_lt cf h).mono fun y hy hy' => lt_asymm hy hy')

theorem volume_frontier_lt {f g : (Fin n → ℝ) → ℝ} (hf : PW f) (hg : PW g)
    (hgood : ∀ p ∈ cmpWalls hf hg, Aff.Good p) : volume (frontier {x | f x < g x}) = 0 :=
  measure_mono_null (frontier_lt_subset hf hg) (volume_wallSet _ hgood)

theorem volume_frontier_le {f g : (Fin n → ℝ) → ℝ} (hf : PW f) (hg : PW g)
    (hgood : ∀ p ∈ cmpWalls hg hf, Aff.Good p) : volume (frontier {x | f x ≤ g x}) = 0 := by
  have : {x | f x ≤ g x} = {x | g x < f x}ᶜ := by ext x; simp
  rw [this, frontier_compl]
  exact volume_frontier_lt hg hf hgood

/-- `psi A B = A·1_{B ≤ A}`. -/
def psi' {A B : (Fin n → ℝ) → ℝ} (hA : PW A) (hB : PW B) : PW fun x => psi (A x) (B x) :=
  (ite_le hB hA hA (ofAff (Aff.const 0))).congr fun x => by simp [psi]

def psiLt' {A B : (Fin n → ℝ) → ℝ} (hA : PW A) (hB : PW B) : PW fun x => psiLt (A x) (B x) :=
  (ite_lt hB hA hA (ofAff (Aff.const 0))).congr fun x => by simp [psiLt]

/-- `v ∘ a`. -/
def capV1' (a : Aff n) : PW fun x => capV1 (a.eval x) :=
  ((min (ofAff (a.lin (1 / 2) (1 / 2))) (ofAff (a.lin (-34 / 39) (32 / 39)))).min
    (ofAff (a.lin (-3 / 2) (57 / 64)))).congr fun x => by
      simp only [Aff.eval_lin, capV1]
      ring_nf

/-- `w ∘ (a, b, c)`. -/
def capW' (a b c : Aff n) : PW fun x => capW (a.eval x) (b.eval x) (c.eval x) :=
  (psi' ((min (ofAff (c.lin (-34 / 107) (66 / 107))) (ofAff (c.lin (-3 / 8) (153 / 256)))).min
    (ofAff (b.lin (-2) 1))) (ofAff (a.lin (1 / 2) (1 / 2)))).congr fun x => by
      simp only [Aff.eval_lin, capW]
      ring_nf

end PW

end

/-- Frontier of an affine strict half-space is null. -/
theorem volume_frontier_aff_lt {n : ℕ} (a b : Aff n) (hab : ∃ i, a.c i ≠ b.c i) :
    volume (frontier {x | a.eval x < b.eval x}) = 0 :=
  measure_mono_null (fun x hx => by
      have := PW.frontier_lt_subset (PW.ofAff a) (PW.ofAff b) hx
      exact this)
    (volume_wallSet _ (by
      intro p hp
      simp only [PW.cmpWalls, PW.ofAff, List.product, List.flatMap, List.map, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hp
      subst hp
      exact hab))

theorem volume_frontier_aff_le {n : ℕ} (a b : Aff n) (hab : ∃ i, a.c i ≠ b.c i) :
    volume (frontier {x | a.eval x ≤ b.eval x}) = 0 := by
  have : {x | a.eval x ≤ b.eval x} = {x | b.eval x < a.eval x}ᶜ := by ext x; simp
  rw [this, frontier_compl]
  obtain ⟨i, hi⟩ := hab
  exact volume_frontier_aff_lt b a ⟨i, Ne.symm hi⟩

/-- `w` is antitone in its second and third arguments. -/
theorem capW_anti {x y z y' z' : ℝ} (hy : y' ≤ y) (hz : z' ≤ z) (hx : 0 ≤ (1 + x) / 2) :
    capW x y z ≤ capW x y' z' := by
  unfold capW psi
  have hA : min (min ((66 - 34 * z) / 107) (153 / 256 - 3 * z / 8)) (1 - 2 * y) ≤
      min (min ((66 - 34 * z') / 107) (153 / 256 - 3 * z' / 8)) (1 - 2 * y') := by
    refine min_le_min (min_le_min ?_ ?_) ?_ <;> linarith
  split_ifs with h1 h2 h2
  · exact hA
  · exact absurd (h1.trans hA) h2
  · linarith
  · exact le_rfl

end Goldbach1745928.V7.Weight
