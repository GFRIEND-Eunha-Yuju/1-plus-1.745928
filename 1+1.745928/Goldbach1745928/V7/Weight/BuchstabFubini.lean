import Goldbach1745928.V7.Weight.BuchstabStep

/-!
# Fubini for `extendDomain` (eunha2)

`∫_{extendDomain D z h} g = ∫_{s ∈ D} ∫_{u ∈ [h, z s)} g (Fin.snoc s u)`.
-/

namespace Goldbach1745928.V7.Weight

open MeasureTheory Set

theorem piFinSuccAbove_last_symm {r : ℕ} (u : ℝ) (s : Fin r → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) (Fin.last r)).symm (u, s) =
      Fin.snoc s u := by
  simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_last']

theorem piFinSuccAbove_last_apply {r : ℕ} (t : Fin (r + 1) → ℝ) :
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) (Fin.last r) t =
      (t (Fin.last r), Fin.init t) := by
  ext
  · simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv]
  · simp [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv, Fin.init]

theorem setIntegral_extendDomain {r : ℕ} (D : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ) (h : ℝ)
    (g : (Fin (r + 1) → ℝ) → ℝ) (hg : IntegrableOn g (extendDomain D z h))
    (hD : MeasurableSet D) (hz : Measurable z) :
    ∫ t in extendDomain D z h, g t = ∫ s in D, ∫ u in Ico h (z s), g (Fin.snoc s u) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) (Fin.last r)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (r + 1) => ℝ) (Fin.last r)
  set S : Set (ℝ × (Fin r → ℝ)) := {p | p.2 ∈ D ∧ h ≤ p.1 ∧ p.1 < z p.2}
  have hS : MeasurableSet S :=
    (measurable_snd hD).inter ((measurableSet_le measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst (hz.comp measurable_snd)))
  have hE : extendDomain D z h = e ⁻¹' S := by
    ext t; simp [extendDomain, S, e]
  set f : ℝ × (Fin r → ℝ) → ℝ := fun p => g (e.symm p)
  have key : ∫ t in e ⁻¹' S, f (e t) = ∫ p in S, f p ∂(volume.prod volume) :=
    hmp.setIntegral_preimage_emb e.measurableEmbedding f S
  have hfe : ∀ t, f (e t) = g t := fun t => by simp [f]
  simp_rw [hfe] at key
  rw [hE, key]
  have hfi : IntegrableOn f S (volume.prod volume) := by
    refine (hmp.integrableOn_comp_preimage e.measurableEmbedding (f := f) (s := S)).mp ?_
    rw [← hE]
    convert hg using 1
    funext t
    simp [f]
  rw [← integral_indicator hS, integral_prod_symm _ ((integrable_indicator_iff hS).mpr hfi)]
  rw [← integral_indicator hD]
  congr 1
  ext s
  by_cases hs : s ∈ D
  · rw [indicator_of_mem hs, ← integral_indicator measurableSet_Ico]
    congr 1
    ext u
    by_cases hu : u ∈ Ico h (z s)
    · rw [indicator_of_mem hu, indicator_of_mem (show (u, s) ∈ S from ⟨hs, hu.1, hu.2⟩)]
      simp only [f, e, piFinSuccAbove_last_symm]
    · rw [indicator_of_notMem hu, indicator_of_notMem]
      exact fun h' => hu ⟨h'.2.1, h'.2.2⟩
  · rw [indicator_of_notMem hs]
    have h0 : ∀ u, S.indicator f (u, s) = 0 := fun u => indicator_of_notMem (fun h' => hs h'.1) _
    simp [h0]

end Goldbach1745928.V7.Weight
