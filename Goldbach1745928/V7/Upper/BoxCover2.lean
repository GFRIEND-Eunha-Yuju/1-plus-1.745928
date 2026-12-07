import Goldbach1745928.V7.Upper.BoxCover1

/-!
# BoxCover, part 2: upper Riemann sums of the simplex density over a grid

Half-open grid cells `∏ (jᵢ h, (jᵢ + 1) h]` in the first `d` exponents. For cells
meeting the region `R' = {t ∈ [a', b'], a_d ≤ 1 - Σ t ≤ b_d + η}`, the Mertens
cell weights `∏ log(vᵢ/uᵢ) / (1 - Σ v)` sum to at most `Rfac α h d` times the
simplex mass of the box thickened by `d h + η`.
-/

open Finset MeasureTheory Set Filter

namespace Goldbach1745928.V7.Upper.BoxCover

open CorrectionGeometry CorrectionGeometry.ExactGrid

/-- The half-open grid cell of index `j` and mesh `h`. -/
def cell {d : ℕ} (h : ℝ) (j : Fin d → ℕ) : Set (Fin d → ℝ) :=
  Set.pi univ fun i => Ioc ((j i : ℝ) * h) (((j i : ℝ) + 1) * h)

/-- First `d` exponents compatible with the box, last exponent `1 - Σ t` up to `+η`. -/
def regionR {d : ℕ} (a b : Fin (d + 1) → ℝ) (η : ℝ) : Set (Fin d → ℝ) :=
  {t | (∀ i, a i.castSucc ≤ t i ∧ t i ≤ b i.castSucc) ∧
    a (Fin.last d) ≤ 1 - ∑ i, t i ∧ 1 - ∑ i, t i ≤ b (Fin.last d) + η}

/-- The Mertens weight of a cell. -/
noncomputable def cellTerm {d : ℕ} (h : ℝ) (j : Fin d → ℕ) : ℝ :=
  (∏ i, Real.log ((((j i : ℝ) + 1) * h) / ((j i : ℝ) * h))) /
    (1 - ∑ i, ((j i : ℝ) + 1) * h)

/-- The cell-wise ratio bound. -/
noncomputable def Rfac (α h : ℝ) (d : ℕ) : ℝ :=
  (1 + h / (α - h)) ^ d * (1 + d * h / (α - d * h))

theorem tendsto_Rfac {α : ℝ} (hα : 0 < α) (d : ℕ) :
    Tendsto (fun h => Rfac α h d) (nhds 0) (nhds 1) := by
  have hc : ContinuousAt (fun h => Rfac α h d) 0 := by
    unfold Rfac
    refine ContinuousAt.mul (ContinuousAt.pow (continuousAt_const.add
      (continuousAt_id.div (by fun_prop) (by simp; exact hα.ne'))) _)
      (continuousAt_const.add ((continuousAt_const.mul continuousAt_id).div (by fun_prop)
        (by simp; exact hα.ne')))
  simpa [Rfac] using hc.tendsto


section Riemann

variable {d : ℕ} {a b : Fin (d + 1) → ℝ} {α h η : ℝ}

theorem mem_cell {h : ℝ} {j : Fin d → ℕ} {t : Fin d → ℝ} :
    t ∈ cell h j ↔ ∀ i, (j i : ℝ) * h < t i ∧ t i ≤ ((j i : ℝ) + 1) * h := by
  simp [cell, Set.mem_pi]

theorem sum_v_eq (h : ℝ) (j : Fin d → ℕ) :
    ∑ i, ((j i : ℝ) + 1) * h = ∑ i, (j i : ℝ) * h + d * h := by
  simp [add_mul, Finset.sum_add_distrib]

/-- Lower bounds on the cell coordinates from a witness in the region. -/
theorem cell_lower (haα : ∀ i, α ≤ a i) {j : Fin d → ℕ} {t : Fin d → ℝ}
    (ht : t ∈ cell h j ∩ regionR a b η) :
    (∀ i, α - h ≤ (j i : ℝ) * h) ∧ α - d * h ≤ 1 - ∑ i, ((j i : ℝ) + 1) * h := by
  obtain ⟨hc, hr⟩ := ht
  rw [mem_cell] at hc
  obtain ⟨hr1, hr2, -⟩ := hr
  refine ⟨fun i => ?_, ?_⟩
  · have := (hr1 i).1; have := (hc i).2; have := haα i.castSucc; linarith
  · have hs : ∑ i, ((j i : ℝ) + 1) * h ≤ ∑ i, (t i + h) :=
      Finset.sum_le_sum fun i _ => by have := (hc i).1; linarith
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
    have := haα (Fin.last d); linarith

theorem cell_subset (hh : 0 < h) (hη : 0 ≤ η) {j : Fin d → ℕ} {t : Fin d → ℝ}
    (ht : t ∈ cell h j ∩ regionR a b η) :
    cell h j ⊆ {s : Fin d → ℝ | simplexCoordinates s ∈
      Icc (fun i => a i - (d * h + η)) (fun i => b i + (d * h + η))} := by
  intro s hs
  obtain ⟨hc, hr1, hr2, hr3⟩ := ht
  rw [mem_cell] at hc hs
  have hd : ∀ i : Fin d, h ≤ d * h := fun i => by
    have : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Fin.pos i).ne'
    nlinarith
  have hup : ∑ i, s i ≤ ∑ i, (t i + h) :=
    Finset.sum_le_sum fun i _ => by have := (hc i).1; have := (hs i).2; linarith
  have hlo : ∑ i, (t i - h) ≤ ∑ i, s i :=
    Finset.sum_le_sum fun i _ => by have := (hc i).2; have := (hs i).1; linarith
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hup hlo
  refine ⟨fun i => ?_, fun i => ?_⟩
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [simplexCoordinates_last]; nlinarith
    · simp only [simplexCoordinates_castSucc]
      have := (hc i).2; have := (hs i).1; have := (hr1 i).1; have := hd i; linarith
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · simp only [simplexCoordinates_last]; nlinarith
    · simp only [simplexCoordinates_castSucc]
      have := (hc i).1; have := (hs i).2; have := (hr1 i).2; have := hd i; linarith

theorem cell_disjoint (hh : 0 < h) {j j' : Fin d → ℕ} (hne : j ≠ j') :
    Disjoint (cell h j) (cell h j') := by
  refine Set.disjoint_left.mpr fun t ht ht' => hne ?_
  rw [mem_cell] at ht ht'
  funext i
  have h1 : (j i : ℝ) < j' i + 1 := by
    have := (ht i).1; have := (ht' i).2
    exact lt_of_mul_lt_mul_right (by linarith) hh.le
  have h2 : (j' i : ℝ) < j i + 1 := by
    have := (ht' i).1; have := (ht i).2
    exact lt_of_mul_lt_mul_right (by linarith) hh.le
  have h1' : j i < j' i + 1 := by exact_mod_cast h1
  have h2' : j' i < j i + 1 := by exact_mod_cast h2
  omega

theorem measurableSet_cell (h : ℝ) (j : Fin d → ℕ) : MeasurableSet (cell h j) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioc

theorem volume_cell (hh : 0 < h) (j : Fin d → ℕ) : volume.real (cell h j) = h ^ d := by
  rw [Measure.real, cell, Real.volume_pi_Ioc, ENNReal.toReal_prod]
  simp [add_mul, hh.le]

theorem cellTerm_le (hh : 0 < h) (hhα : h < α) (hdα : d * h < α) {j : Fin d → ℕ}
    (hu : ∀ i, α - h ≤ (j i : ℝ) * h) (hA : α - d * h ≤ 1 - ∑ i, ((j i : ℝ) + 1) * h) :
    cellTerm h j ≤ Rfac α h d *
      (h ^ d * ((∏ i, 1 / (((j i : ℝ) + 1) * h)) * (1 / (1 - ∑ i, (j i : ℝ) * h)))) := by
  have hαh : 0 < α - h := by linarith
  have hαdh : 0 < α - d * h := by linarith
  have upos : ∀ i, 0 < (j i : ℝ) * h := fun i => by linarith [hu i]
  have vpos : ∀ i, 0 < ((j i : ℝ) + 1) * h := fun i => by linarith [upos i]
  set A := 1 - ∑ i, ((j i : ℝ) + 1) * h with hAdef
  set B := 1 - ∑ i, (j i : ℝ) * h with hBdef
  have hBA : B = A + d * h := by rw [hAdef, hBdef, sum_v_eq]; ring
  have Apos : 0 < A := by linarith
  have Bpos : 0 < B := by rw [hBA]; nlinarith
  set R1 := 1 + h / (α - h)
  set R2 := 1 + d * h / (α - d * h)
  have R1pos : 0 < R1 := by positivity
  have R2pos : 0 < R2 := by have : (0:ℝ) ≤ d := by positivity
                            positivity
  -- log bound
  have hlog : ∏ i, Real.log ((((j i : ℝ) + 1) * h) / ((j i : ℝ) * h)) ≤
      ∏ i, (h * (1 / ((j i : ℝ) * h))) := by
    refine Finset.prod_le_prod (fun i _ => Real.log_nonneg ?_) fun i _ => ?_
    · rw [le_div_iff₀ (upos i)]; linarith
    · refine (Real.log_le_sub_one_of_pos (div_pos (vpos i) (upos i))).trans (le_of_eq ?_)
      rw [div_sub_one (upos i).ne', mul_one_div]; congr 1; ring
  have hP : ∏ i, (h * (1 / ((j i : ℝ) * h))) ≤ ∏ i, (h * (R1 * (1 / (((j i : ℝ) + 1) * h)))) := by
    refine Finset.prod_le_prod (fun i _ => by have := upos i; positivity) fun i _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ hh.le
    rw [mul_one_div, div_le_div_iff₀ (upos i) (vpos i), one_mul]
    have : h ≤ h / (α - h) * ((j i : ℝ) * h) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hαh]; nlinarith [hu i]
    show ((j i : ℝ) + 1) * h ≤ (1 + h / (α - h)) * ((j i : ℝ) * h)
    nlinarith
  have hQ : 1 / A ≤ R2 * (1 / B) := by
    rw [mul_one_div, div_le_div_iff₀ Apos Bpos, one_mul, hBA]
    have : d * h ≤ d * h / (α - d * h) * A := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hαdh]
      have : (0:ℝ) ≤ d * h := by positivity
      nlinarith
    show A + d * h ≤ (1 + d * h / (α - d * h)) * A
    nlinarith
  simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at hP hlog
  unfold cellTerm Rfac
  rw [div_eq_mul_one_div]
  have h0 : 0 ≤ ∏ i, Real.log ((((j i : ℝ) + 1) * h) / ((j i : ℝ) * h)) :=
    Finset.prod_nonneg fun i _ => Real.log_nonneg (by rw [le_div_iff₀ (upos i)]; linarith)
  calc (∏ i, Real.log ((((j i : ℝ) + 1) * h) / ((j i : ℝ) * h))) * (1 / A)
      ≤ (h ^ d * (R1 ^ d * ∏ i, 1 / (((j i : ℝ) + 1) * h))) * (R2 * (1 / B)) :=
        mul_le_mul (hlog.trans hP) hQ (by positivity) (by positivity)
    _ = R1 ^ d * R2 * (h ^ d * ((∏ i, 1 / (((j i : ℝ) + 1) * h)) * (1 / B))) := by ring

theorem integral_cell_ge (hh : 0 < h) {j : Fin d → ℕ} (hupos : ∀ i, 0 < (j i : ℝ) * h)
    (hA : 0 < 1 - ∑ i, ((j i : ℝ) + 1) * h) (hint : IntegrableOn reciprocalDensity (cell h j)) :
    h ^ d * ((∏ i, 1 / (((j i : ℝ) + 1) * h)) * (1 / (1 - ∑ i, (j i : ℝ) * h))) ≤
      ∫ t in cell h j, reciprocalDensity t := by
  have hm := measurableSet_cell h j
  have hfin : volume (cell h j) ≠ ⊤ := by
    rw [cell, Real.volume_pi_Ioc]; exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top
  have := setIntegral_ge_of_const_le hm hfin (c :=
    (∏ i, 1 / (((j i : ℝ) + 1) * h)) * (1 / (1 - ∑ i, (j i : ℝ) * h))) ?_ hint
  · rwa [volume_cell hh, smul_eq_mul] at this
  intro t ht
  rw [mem_cell] at ht
  have tpos : ∀ i, 0 < t i := fun i => (hupos i).trans (ht i).1
  have hs1 : ∑ i, (j i : ℝ) * h ≤ ∑ i, t i := Finset.sum_le_sum fun i _ => (ht i).1.le
  have hs2 : ∑ i, t i ≤ ∑ i, ((j i : ℝ) + 1) * h := Finset.sum_le_sum fun i _ => (ht i).2
  unfold reciprocalDensity
  refine mul_le_mul (Finset.prod_le_prod (fun i _ => ?_) fun i _ => ?_) ?_ ?_ ?_
  · have := (hupos i).trans (ht i).1; have := (ht i).2; positivity
  · exact one_div_le_one_div_of_le (tpos i) (ht i).2
  · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  · have : 0 < 1 - ∑ i, (j i : ℝ) * h := by linarith
    positivity
  · exact Finset.prod_nonneg fun i _ => (one_div_pos.mpr (tpos i)).le

end Riemann

theorem cells_riemann {d : ℕ} {a b : Fin (d + 1) → ℝ} {α h η : ℝ} (_hα : 0 < α)
    (haα : ∀ i, α ≤ a i) (hh : 0 < h) (hη : 0 ≤ η) (hdh : d * h + η < α) (hhα : h < α)
    (J : Finset (Fin d → ℕ)) (hJ : ∀ j ∈ J, (cell h j ∩ regionR a b η).Nonempty) :
    ∑ j ∈ J, cellTerm h j ≤
      Rfac α h d * simplexMass d (Icc (fun i => a i - (d * h + η)) (fun i => b i + (d * h + η))) := by
  set T := {s : Fin d → ℝ | simplexCoordinates s ∈
      Icc (fun i => a i - (d * h + η)) (fun i => b i + (d * h + η))} with hT
  have hdα : (d : ℝ) * h < α := by linarith
  have ha' : ∀ i, 0 < a i - (d * h + η) := fun i => by linarith [haα i]
  have hTint : IntegrableOn reciprocalDensity T := integrableOn_reciprocalDensity ha'
  have hsub : ∀ j ∈ J, cell h j ⊆ T := fun j hj =>
    let ⟨_, ht⟩ := hJ j hj; cell_subset hh hη ht
  have hint : ∀ j ∈ J, IntegrableOn reciprocalDensity (cell h j) := fun j hj =>
    hTint.mono_set (hsub j hj)
  have hR : 0 ≤ Rfac α h d := by
    unfold Rfac
    have : 0 < α - h := by linarith
    have : 0 < α - d * h := by linarith
    positivity
  have step : ∀ j ∈ J, cellTerm h j ≤ Rfac α h d * ∫ t in cell h j, reciprocalDensity t := by
    intro j hj
    obtain ⟨t, ht⟩ := hJ j hj
    obtain ⟨hu, hA⟩ := cell_lower haα ht
    refine (cellTerm_le hh hhα hdα hu hA).trans (mul_le_mul_of_nonneg_left ?_ hR)
    exact integral_cell_ge hh (fun i => by linarith [hu i]) (by linarith) (hint j hj)
  calc ∑ j ∈ J, cellTerm h j ≤ ∑ j ∈ J, Rfac α h d * ∫ t in cell h j, reciprocalDensity t :=
        Finset.sum_le_sum step
    _ = Rfac α h d * ∫ t in ⋃ j ∈ J, cell h j, reciprocalDensity t := by
        rw [← Finset.mul_sum, integral_biUnion_finset J (fun j _ => measurableSet_cell h j)
          (fun j _ j' _ hne => cell_disjoint hh hne) hint]
    _ ≤ Rfac α h d * simplexMass d (Icc (fun i => a i - (d * h + η)) (fun i => b i + (d * h + η))) := by
        refine mul_le_mul_of_nonneg_left ?_ hR
        refine setIntegral_mono_set hTint ?_ (Set.iUnion₂_subset hsub).eventuallyLE
        exact ae_restrict_of_forall_mem (measurableSet_preimage_Icc _ _) fun t ht =>
          reciprocalDensity_nonneg_of_mem ha' ht

end Goldbach1745928.V7.Upper.BoxCover
