import Goldbach1745928.V7.Upper.BoxLimit2
import Goldbach1745928.SieveCalculus

/-!
# V7 §4, limit of the four-mark density: one Buchstab descent step via (B)

`md Φ A h R - md Φ A b R = md Γ (descD A h b) (t_last) (R ∘ init)`, by
`scaled_profile_integral` in the last coordinate and Fubini.
-/

open Finset MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Upper

open Transfer Sieve

/-- The domain of the next mark `h ≤ u < b(x)` above `x ∈ A`. -/
def descD {n : ℕ} (A : Set (Fin n → ℝ)) (h : ℝ) (b : (Fin n → ℝ) → ℝ) :
    Set (Fin (n + 1) → ℝ) :=
  {t | Fin.init t ∈ A ∧ h ≤ t (Fin.last n) ∧ t (Fin.last n) < b (Fin.init t)}

theorem measurable_init {n : ℕ} : Measurable (fun t : Fin (n + 1) → ℝ => Fin.init t) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

theorem measurableSet_descD {n : ℕ} {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) (h : ℝ)
    {b : (Fin n → ℝ) → ℝ} (hb : Measurable b) : MeasurableSet (descD A h b) := by
  have hl : Measurable (fun t : Fin (n + 1) → ℝ => t (Fin.last n)) := measurable_pi_apply _
  exact (measurable_init hA).inter ((measurableSet_le measurable_const hl).inter
    (measurableSet_lt hl (hb.comp measurable_init)))

theorem descD_sub_hbox {n : ℕ} {A : Set (Fin n → ℝ)} {h : ℝ} (hAb : A ⊆ hbox n h)
    {b : (Fin n → ℝ) → ℝ} (hbA : ∀ x ∈ A, b x ≤ 1) : descD A h b ⊆ hbox (n + 1) h := by
  intro t ⟨h1, h2, h3⟩
  rw [mem_hbox]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact ⟨h2, by linarith [hbA _ h1]⟩
  · exact (mem_hbox.1 (hAb h1)) j

theorem snoc_mem_descD {n : ℕ} {A : Set (Fin n → ℝ)} {h : ℝ} {b : (Fin n → ℝ) → ℝ}
    (x : Fin n → ℝ) (u : ℝ) : (Fin.snoc x u : Fin (n + 1) → ℝ) ∈ descD A h b ↔
      x ∈ A ∧ u ∈ Ico h (b x) := by
  simp [descD, Fin.init_snoc, Fin.snoc_last]

theorem piFinSuccAbove_last_symm {n : ℕ} (u : ℝ) (x : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm (u, x) = Fin.snoc x u := by
  simp; rfl

/-- Fubini in the last coordinate over `descD`. -/
theorem setIntegral_descD {n : ℕ} {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) {h : ℝ}
    {b : (Fin n → ℝ) → ℝ} (hb : Measurable b) {G : (Fin (n + 1) → ℝ) → ℝ}
    (hG : IntegrableOn G (descD A h b)) :
    ∫ t in descD A h b, G t = ∫ x in A, ∫ u in Ico h (b x), G (Fin.snoc x u) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last n)
  have hD := measurableSet_descD hA h hb
  rw [← integral_indicator hD, ← hmp.symm.integral_comp']
  have hK : Integrable ((descD A h b).indicator G ∘ e.symm) (volume.prod volume) :=
    hmp.symm.integrable_comp_of_integrable ((integrable_indicator_iff hD).2 hG)
  have hP := integral_prod_symm _ hK
  simp only [Function.comp_apply] at hP
  rw [hP, ← integral_indicator hA]
  congr 1; funext x
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx, ← integral_indicator measurableSet_Ico]
    congr 1; funext u
    simp only [e, piFinSuccAbove_last_symm]
    by_cases hu : u ∈ Ico h (b x)
    · rw [indicator_of_mem ((snoc_mem_descD x u).2 ⟨hx, hu⟩), indicator_of_mem hu]
    · rw [indicator_of_notMem (fun H => hu ((snoc_mem_descD x u).1 H).2),
        indicator_of_notMem hu]
  · rw [indicator_of_notMem hx]
    have : ∀ u, (descD A h b).indicator G (e.symm (u, x)) = 0 := fun u => by
      simp only [e, piFinSuccAbove_last_symm]
      exact indicator_of_notMem (fun H => hx ((snoc_mem_descD x u).1 H).1) _
    simp [this]

/-- The pointwise form of one descent step: (B) on `[h, b]` divided by `∏ x`. -/
theorem descent_pointwise {n : ℕ} {Φ Γ : ℝ → ℝ} {s₀ : ℝ} (hs₀ : 0 ≤ s₀) (hΓc : Continuous Γ)
    (hd : ∀ s, s₀ < s → HasDerivAt (fun u => u * Φ u) (Γ (s - 1)) s) {h : ℝ} (hh : 0 < h)
    {b R : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} (hx : x ∈ hbox n h) (hbx : h ≤ b x)
    (hs : ∀ u, h ≤ u → u ≤ b x → s₀ < (R x - ∑ i, x i) / u) :
    mdI Φ (fun _ => h) R x - mdI Φ b R x =
      ∫ u in Ico h (b x), mdI Γ (fun t => t (Fin.last n)) (fun t => R (Fin.init t))
        (Fin.snoc x u) := by
  set S := R x - ∑ i, x i
  have hP : 0 < ∏ i, x i := lt_of_lt_of_le (by positivity) (prod_ge_pow hh hx)
  have hS : 0 < S := by
    have := hs h le_rfl hbx
    have : 0 < S / h := lt_of_le_of_lt hs₀ this
    exact (div_pos_iff_of_pos_right hh).1 this
  have hpos : ∀ u ∈ uIcc h (b x), 0 < u := fun u hu => by
    rw [uIcc_of_le hbx] at hu; exact lt_of_lt_of_le hh hu.1
  have hB := SieveCalculus.scaled_profile_integral Φ Γ (R := S) (a := h) (b := b x) hS.ne'
    (fun u hu => (hpos u hu).ne') (fun u hu => by
      rw [uIcc_of_le hbx] at hu; exact hd _ (hs u hu.1 hu.2))
    (by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.div ?_ (continuousOn_id.pow 2) fun u hu => (pow_pos (hpos u hu) 2).ne'
      exact hΓc.comp_continuousOn
        ((continuousOn_const.div continuousOn_id fun u hu => (hpos u hu).ne').sub continuousOn_const))
  rw [intervalIntegral.integral_of_le hbx, ← integral_Ico_eq_integral_Ioc] at hB
  have e1 : ∀ u ∈ Ico h (b x), mdI Γ (fun t => t (Fin.last n)) (fun t => R (Fin.init t))
      (Fin.snoc x u) = Γ (S / u - 1) / u ^ 2 / ∏ i, x i := by
    intro u hu
    have hu0 : 0 < u := lt_of_lt_of_le hh hu.1
    simp only [mdI, Fin.init_snoc, Fin.snoc_last, Fin.sum_univ_castSucc, Fin.prod_univ_castSucc,
      Fin.snoc_castSucc]
    rw [show (R x - (∑ i, x i + u)) / u = S / u - 1 by simp only [S]; field_simp; ring]
    ring
  rw [setIntegral_congr_fun measurableSet_Ico e1, integral_div, ← hB]
  simp only [mdI]
  field_simp
  rfl

/-- One Buchstab descent step through (B). -/
theorem descent {n : ℕ} {Φ Γ : ℝ → ℝ} {s₀ : ℝ} (hs₀ : 0 ≤ s₀) (hΦc : Continuous Φ)
    (hΓc : Continuous Γ) (hΦb : ∀ s, |Φ s| ≤ 1) (hΓb : ∀ s, |Γ s| ≤ 1)
    (hd : ∀ s, s₀ < s → HasDerivAt (fun u => u * Φ u) (Γ (s - 1)) s) {h : ℝ} (hh : 0 < h)
    {A : Set (Fin n → ℝ)} (hA : MeasurableSet A) (hAb : A ⊆ hbox n h)
    {b R : (Fin n → ℝ) → ℝ} (hbm : Measurable b) (hRm : Measurable R)
    (hbA : ∀ x ∈ A, h ≤ b x ∧ b x ≤ 1)
    (hs : ∀ x ∈ A, ∀ u, h ≤ u → u ≤ b x → s₀ < (R x - ∑ i, x i) / u) :
    markedDensity Φ A (fun _ => h) R - markedDensity Φ A b R =
      markedDensity Γ (descD A h b) (fun t => t (Fin.last n)) (fun t => R (Fin.init t)) := by
  simp only [markedDensity_eq]
  have hl : Measurable (fun t : Fin (n + 1) → ℝ => t (Fin.last n)) := measurable_pi_apply _
  have hG : IntegrableOn (mdI Γ (fun t => t (Fin.last n)) (fun t => R (Fin.init t)))
      (descD A h b) :=
    integrableOn_mdI hΓc hΓb hl (hRm.comp measurable_init) hh (measurableSet_descD hA h hbm)
      (descD_sub_hbox hAb fun x hx => (hbA x hx).2) fun t ht => ht.2.1
  rw [setIntegral_descD hA hbm hG, ← mul_sub, ← integral_sub]
  · congr 1
    exact setIntegral_congr_fun hA fun x hx =>
      descent_pointwise hs₀ hΓc hd hh (hAb hx) (hbA x hx).1 (hs x hx)
  · exact integrableOn_mdI hΦc hΦb measurable_const hRm hh hA hAb fun _ _ => le_rfl
  · exact integrableOn_mdI hΦc hΦb hbm hRm hh hA hAb fun x hx => (hbA x hx).1

end Goldbach1745928.V7.Upper
