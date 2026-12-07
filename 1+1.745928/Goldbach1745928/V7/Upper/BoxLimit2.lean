import Goldbach1745928.V7.Upper.BoxLimit1

/-!
# V7 §4, limit of the four-mark density: measurability and bounded integrals
-/

open Finset MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Upper

open Transfer Sieve

theorem continuous_vCap : Continuous vCap := by
  unfold vCap; fun_prop

theorem measurable_psiCap {α : Type*} [MeasurableSpace α] {A B : α → ℝ} (hA : Measurable A)
    (hB : Measurable B) : Measurable (fun x => psiCap (A x) (B x)) := by
  unfold psiCap
  exact Measurable.ite (measurableSet_le hB hA) hA measurable_const

theorem measurable_wCap {α : Type*} [MeasurableSpace α] {x y z : α → ℝ} (hx : Measurable x)
    (hy : Measurable y) (hz : Measurable z) : Measurable (fun a => wCap (x a) (y a) (z a)) := by
  unfold wCap
  apply measurable_psiCap
  · fun_prop
  · fun_prop

theorem measurable_T3v : Measurable T3v := by
  have h0 : Measurable (fun t : Fin 3 → ℝ => t 0) := measurable_pi_apply 0
  have h1 : Measurable (fun t : Fin 3 → ℝ => t 1) := measurable_pi_apply 1
  have h2 : Measurable (fun t : Fin 3 → ℝ => t 2) := measurable_pi_apply 2
  have hv := continuous_vCap.measurable
  unfold T3v T3Cap
  refine Measurable.ite (measurableSet_le h0 measurable_const) ?_ (hv.comp h0)
  unfold VCap
  refine Measurable.max (Measurable.max (Measurable.max (hv.comp h0) (hv.comp h1))
    (Measurable.max (hv.comp (h0.add h1)) (hv.comp ((h0.add h1).add h2))))
    (Measurable.max (Measurable.max (measurable_wCap h0 h1 h2) (measurable_wCap h0 h2 h1))
      (Measurable.max (measurable_psiCap (hv.comp (h0.add h2)) ((h0.add (measurable_const.mul h1)).add h2))
        (measurable_psiCap (hv.comp (h1.add h2)) (((measurable_const.mul h0).add h1).add h2))))

/-- The box `[h, 1]^r`. -/
def hbox (r : ℕ) (h : ℝ) : Set (Fin r → ℝ) := Icc (fun _ => h) (fun _ => 1)

theorem volume_hbox_lt_top (r : ℕ) (h : ℝ) : volume (hbox r h) < ⊤ := by
  unfold hbox; rw [Real.volume_Icc_pi]; exact ENNReal.prod_lt_top fun _ _ => ENNReal.ofReal_lt_top

theorem volume_real_le_one {r : ℕ} {h : ℝ} (hh : 0 ≤ h) {D : Set (Fin r → ℝ)}
    (hD : D ⊆ hbox r h) : volume.real D ≤ 1 := by
  have h1 : volume D ≤ 1 := by
    refine (measure_mono hD).trans ?_
    unfold hbox; rw [Real.volume_Icc_pi]
    refine Finset.prod_le_one' fun _ _ => ?_
    rw [ENNReal.ofReal_le_one]; linarith
  have : volume.real D = (volume D).toReal := rfl
  rw [this]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)

theorem mem_hbox {r : ℕ} {h : ℝ} {t : Fin r → ℝ} : t ∈ hbox r h ↔ ∀ i, h ≤ t i ∧ t i ≤ 1 := by
  simp only [hbox, Set.mem_Icc, Pi.le_def]
  exact ⟨fun ⟨a, b⟩ i => ⟨a i, b i⟩, fun H => ⟨fun i => (H i).1, fun i => (H i).2⟩⟩

theorem prod_ge_pow {r : ℕ} {h : ℝ} (hh : 0 < h) {t : Fin r → ℝ} (ht : t ∈ hbox r h) :
    h ^ r ≤ ∏ i, t i := by
  rw [mem_hbox] at ht
  have := Finset.prod_le_prod (s := univ) (f := fun _ => h) (g := t)
    (fun _ _ => hh.le) (fun i _ => (ht i).1)
  simpa using this

/-- The integrand of `markedDensity`. -/
noncomputable def mdI {r : ℕ} (Φ : ℝ → ℝ) (z T : (Fin r → ℝ) → ℝ) (t : Fin r → ℝ) : ℝ :=
  Φ ((T t - ∑ i, t i) / z t) / (z t * ∏ i, t i)

theorem markedDensity_eq {r : ℕ} (Φ : ℝ → ℝ) (D : Set (Fin r → ℝ)) (z T : (Fin r → ℝ) → ℝ) :
    markedDensity Φ D z T = 4 * ∫ t in D, mdI Φ z T t := rfl

theorem measurable_mdI {r : ℕ} {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {z T : (Fin r → ℝ) → ℝ}
    (hz : Measurable z) (hT : Measurable T) : Measurable (mdI Φ z T) := by
  unfold mdI
  refine (hΦ.measurable.comp ((hT.sub ?_).div hz)).div (hz.mul ?_)
  · exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  · exact Finset.measurable_prod _ fun i _ => measurable_pi_apply i

theorem abs_mdI_le {r : ℕ} {Φ : ℝ → ℝ} (hΦb : ∀ s, |Φ s| ≤ 1) {z T : (Fin r → ℝ) → ℝ}
    {h : ℝ} (hh : 0 < h) {t : Fin r → ℝ} (ht : t ∈ hbox r h) (hz : h ≤ z t) :
    |mdI Φ z T t| ≤ 1 / h ^ (r + 1) := by
  unfold mdI
  have hp := prod_ge_pow hh ht
  have hpos : 0 < h ^ (r + 1) := by positivity
  have hle : h ^ (r + 1) ≤ z t * ∏ i, t i := by
    rw [pow_succ']; exact mul_le_mul hz hp (by positivity) (by linarith)
  rw [abs_div, abs_of_pos (hpos.trans_le hle)]
  exact div_le_div₀ zero_le_one (hΦb _) hpos hle

theorem integrableOn_mdI {r : ℕ} {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (hΦb : ∀ s, |Φ s| ≤ 1)
    {z T : (Fin r → ℝ) → ℝ} (hz : Measurable z) (hT : Measurable T) {h : ℝ} (hh : 0 < h)
    {D : Set (Fin r → ℝ)} (hD : MeasurableSet D) (hDb : D ⊆ hbox r h)
    (hzD : ∀ t ∈ D, h ≤ z t) : IntegrableOn (mdI Φ z T) D := by
  refine Measure.integrableOn_of_bounded (M := 1 / h ^ (r + 1))
    ((measure_mono hDb).trans_lt (volume_hbox_lt_top r h)).ne
    (measurable_mdI hΦ hz hT).aestronglyMeasurable ?_
  rw [ae_restrict_iff' hD]
  exact Eventually.of_forall fun t ht => abs_mdI_le hΦb hh (hDb ht) (hzD t ht)

end Goldbach1745928.V7.Upper
