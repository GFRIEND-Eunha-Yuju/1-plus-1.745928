import Goldbach1745928.V7.Upper.BoxDefs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Generic tools for `BoxWalls`: null hyperplanes, piecewise continuity, frontiers
-/

open Finset MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Upper

/-- Affine hyperplanes in `Fin n → ℝ` are null. -/
theorem w_volume_affine_eq_zero {n : ℕ} (a : Fin n → ℝ) (c : ℝ) (ha : a ≠ 0) :
    volume {t : Fin n → ℝ | ∑ i, a i * t i + c = 0} = 0 := by
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, a i • LinearMap.proj i
  have hL : ∀ t, L t = ∑ i, a i * t i := fun t => by
    simp [L, LinearMap.sum_apply]
  rcases (Set.eq_empty_or_nonempty {t : Fin n → ℝ | ∑ i, a i * t i + c = 0}) with h | ⟨p, hp⟩
  · rw [h, measure_empty]
  let s : AffineSubspace ℝ (Fin n → ℝ) := AffineSubspace.mk' p (LinearMap.ker L)
  have hp' : ∑ i, a i * p i + c = 0 := hp
  have hs : (s : Set (Fin n → ℝ)) = {t | ∑ i, a i * t i + c = 0} := by
    ext x
    simp only [SetLike.mem_coe, s, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub,
      hL, Set.mem_ofPred_eq, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  have htop : s ≠ ⊤ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    intro htop
    have hmem : p + Pi.single i 1 ∈ s := by rw [htop]; exact AffineSubspace.mem_top _ _ _
    rw [← SetLike.mem_coe, hs] at hmem
    simp only [Set.mem_ofPred_eq, Pi.add_apply, mul_add, Finset.sum_add_distrib] at hmem
    have h1 : ∑ j, a j * (Pi.single i (1 : ℝ) : Fin n → ℝ) j = a i := by
      simp [Pi.single_apply, mul_ite]
    rw [h1] at hmem
    exact hi (by simpa using (by linarith : a i = 0))
  rw [← hs]
  exact Measure.addHaar_affineSubspace volume s htop

/-- Coordinate hyperplanes are null. -/
theorem w_volume_coord {n : ℕ} (i : Fin n) (c : ℝ) :
    volume {t : Fin n → ℝ | t i = c} = 0 := by
  have h := w_volume_affine_eq_zero (Pi.single i 1) (-c) (by
    intro h0; simpa using congrFun h0 i)
  refine measure_mono_null (fun t ht => ?_) h
  simp only [Set.mem_ofPred_eq] at ht ⊢
  simp [Pi.single_apply, ht]

/-- Three-variable affine planes are null. -/
theorem w_volume_affine3 (a0 a1 a2 c : ℝ) (ha : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0) :
    volume {t : Fin 3 → ℝ | a0 * t 0 + a1 * t 1 + a2 * t 2 + c = 0} = 0 := by
  have h := w_volume_affine_eq_zero ![a0, a1, a2] c (by
    intro h0
    rcases ha with ha | ha | ha
    · exact ha (by simpa using congrFun h0 0)
    · exact ha (by simpa using congrFun h0 1)
    · exact ha (by simpa using congrFun h0 2))
  simpa [Fin.sum_univ_three] using h

/-- `ψ(A, B)` is continuous where `A ≠ B`. -/
theorem w_continuousAt_psiCap {X : Type*} [TopologicalSpace X] {A B : X → ℝ} {x : X}
    (hA : ContinuousAt A x) (hB : ContinuousAt B x) (hne : A x ≠ B x) :
    ContinuousAt (fun y => psiCap (A y) (B y)) x := by
  unfold psiCap
  rcases hne.lt_or_gt with h | h
  · refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [hA.eventually_lt hB h] with y hy
    rw [if_neg (not_le.mpr hy)]
  · refine hA.congr ?_
    filter_upwards [hB.eventually_lt hA h] with y hy
    rw [if_pos hy.le]

/-- A point near which membership is constant is not in the frontier. -/
theorem w_not_mem_frontier {X : Type*} [TopologicalSpace X] {S : Set X} {x : X}
    (h : ∀ᶠ y in 𝓝 x, (y ∈ S ↔ x ∈ S)) : x ∉ frontier S := by
  intro hx
  by_cases hxS : x ∈ S
  · have : S ∈ 𝓝 x := by filter_upwards [h] with y hy; exact hy.mpr hxS
    exact hx.2 (mem_interior_iff_mem_nhds.mpr this)
  · have : Sᶜ ∈ 𝓝 x := by filter_upwards [h] with y hy; exact fun h' => hxS (hy.mp h')
    have hc := hx.1
    rw [mem_closure_iff_nhds] at hc
    obtain ⟨y, hy1, hy2⟩ := hc _ this
    exact hy1 hy2

/-- Preimages of null sets under `init3` are null. -/
theorem w_volume_init3_preimage {S : Set (Fin 3 → ℝ)} (hS : volume S = 0) :
    volume (init3 ⁻¹' S) = 0 := by
  have hm := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)
  have e : init3 ⁻¹' S =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) (Fin.last 3)) ⁻¹' (univ ×ˢ S) := by
    ext t
    have h3 : Fin.removeNth 3 t = init3 t := by
      funext i; simp only [Fin.removeNth, init3]
      rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.succAbove_last]
    simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, h3]
  rw [e, hm.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod, hS, mul_zero]

/-- A set covered by three nonzero affine planes is null. -/
theorem w_null_cover3 {S : Set (Fin 3 → ℝ)} (a0 a1 a2 ca b0 b1 b2 cb c0 c1 c2 cc : ℝ)
    (ha : a0 ≠ 0 ∨ a1 ≠ 0 ∨ a2 ≠ 0) (hb : b0 ≠ 0 ∨ b1 ≠ 0 ∨ b2 ≠ 0)
    (hc : c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0)
    (hS : ∀ t ∈ S, a0 * t 0 + a1 * t 1 + a2 * t 2 + ca = 0 ∨
      b0 * t 0 + b1 * t 1 + b2 * t 2 + cb = 0 ∨ c0 * t 0 + c1 * t 1 + c2 * t 2 + cc = 0) :
    volume S = 0 := by
  refine measure_mono_null (fun t ht => ?_) (measure_union_null (w_volume_affine3 _ _ _ ca ha)
    (measure_union_null (w_volume_affine3 _ _ _ cb hb) (w_volume_affine3 _ _ _ cc hc)))
  exact hS t ht

theorem w_volume_coord_eq {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    volume {t : Fin n → ℝ | t i = t j} = 0 := by
  have h := w_volume_affine_eq_zero (Pi.single i 1 - Pi.single j 1) 0 (by
    intro h0; have := congrFun h0 i; simp [Pi.single_apply, hij] at this)
  refine measure_mono_null (fun t ht => ?_) h
  simp only [Set.mem_ofPred_eq] at ht ⊢
  simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ht]

theorem w_fr_inter {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}
    {A B : Set X} (hA : μ (frontier A) = 0) (hB : μ (frontier B) = 0) :
    μ (frontier (A ∩ B)) = 0 :=
  measure_mono_null ((frontier_inter_subset A B).trans
    (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null hA hB)

theorem w_fr_const_le {n : ℕ} (i : Fin n) (c : ℝ) :
    volume (frontier {t : Fin n → ℝ | c ≤ t i}) = 0 :=
  measure_mono_null ((frontier_le_subset_eq continuous_const (continuous_apply i)).trans
    (fun t ht => (show c = t i from ht).symm)) (w_volume_coord i c)

theorem w_fr_lt_const {n : ℕ} (i : Fin n) (c : ℝ) :
    volume (frontier {t : Fin n → ℝ | t i < c}) = 0 :=
  measure_mono_null (frontier_lt_subset_eq (continuous_apply i) continuous_const)
    (w_volume_coord i c)

theorem w_fr_lt {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    volume (frontier {t : Fin n → ℝ | t i < t j}) = 0 :=
  measure_mono_null (frontier_lt_subset_eq (continuous_apply i) (continuous_apply j))
    (w_volume_coord_eq hij)

theorem w_continuous_init3 : Continuous init3 := continuous_pi fun i => continuous_apply _

theorem w_measurable_init3 : Measurable init3 := w_continuous_init3.measurable

/-- The frontier of an open box is null. -/
theorem w_frontier_Ioo_null {n : ℕ} [NeZero n] (lo hi : Fin n → ℝ) :
    volume (frontier (Set.Ioo lo hi)) = 0 := by
  refine measure_mono_null (t := ⋃ i, ({t : Fin n → ℝ | t i = lo i} ∪ {t | t i = hi i}))
    ?_ (measure_iUnion_null fun i => measure_union_null (w_volume_coord i _) (w_volume_coord i _))
  intro t ht
  by_contra hc
  simp only [mem_iUnion, mem_union, Set.mem_ofPred_eq, not_exists, not_or] at hc
  have hcl : t ∈ Icc lo hi := closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc ht.1
  have hlt : ∀ i, lo i < t i ∧ t i < hi i := fun i =>
    ⟨lt_of_le_of_ne (hcl.1 i) (Ne.symm (hc i).1), lt_of_le_of_ne (hcl.2 i) (hc i).2⟩
  let U := Set.pi univ (fun i => Ioo (lo i) (hi i))
  have hUo : IsOpen U := isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
  have htU : t ∈ U := fun i _ => hlt i
  have hU : U ⊆ Ioo lo hi := fun s hs =>
    ⟨Pi.lt_def.mpr ⟨fun i => (hs i trivial).1.le, 0, (hs 0 trivial).1⟩,
      Pi.lt_def.mpr ⟨fun i => (hs i trivial).2.le, 0, (hs 0 trivial).2⟩⟩
  exact ht.2 (mem_interior.mpr ⟨U, hU, hUo, htU⟩)

/-- The frontier of an open product cell is null. -/
theorem w_frontier_cell_null {n : ℕ} (lo hi : Fin n → ℝ) :
    volume (frontier (Set.pi univ fun i => Ioo (lo i) (hi i))) = 0 := by
  refine measure_mono_null (t := ⋃ i, ({t : Fin n → ℝ | t i = lo i} ∪ {t | t i = hi i}))
    ?_ (measure_iUnion_null fun i => measure_union_null (w_volume_coord i _) (w_volume_coord i _))
  intro t ht
  by_contra hc
  simp only [mem_iUnion, mem_union, Set.mem_ofPred_eq, not_exists, not_or] at hc
  have hsub : (Set.pi univ fun i => Ioo (lo i) (hi i)) ⊆ Icc lo hi :=
    fun s hs => ⟨fun i => (hs i trivial).1.le, fun i => (hs i trivial).2.le⟩
  have hcl : t ∈ Icc lo hi := closure_minimal hsub isClosed_Icc ht.1
  have hlt : ∀ i, lo i < t i ∧ t i < hi i := fun i =>
    ⟨lt_of_le_of_ne (hcl.1 i) (Ne.symm (hc i).1), lt_of_le_of_ne (hcl.2 i) (hc i).2⟩
  have hUo : IsOpen (Set.pi univ fun i => Ioo (lo i) (hi i)) :=
    isOpen_set_pi finite_univ fun i _ => isOpen_Ioo
  exact ht.2 (hUo.interior_eq.symm ▸ fun i _ => hlt i)

end Goldbach1745928.V7.Upper
