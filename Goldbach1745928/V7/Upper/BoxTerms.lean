import Goldbach1745928.V7.Upper.BoxTermDefs
import Goldbach1745928.V7.Upper.BoxFour

/-!
# V7 §4: the hypotheses of `lem:marked-transfer` for the six marked terms

Regularity (`MarkedTerm.Regular h`) and the legality hypotheses (`UpperHyp k`,
`LowerHyp k`) on boxes of rank `2 ≤ k ≤ 11`, from the pointwise legality lemmas
of `BoxLegal.lean` and the wall lemmas of `BoxWalls.lean`.
-/

open Finset MeasureTheory Set Filter Topology

namespace Goldbach1745928.V7.Upper

open Transfer

/-- Local legality (`LegalNear`: all marks near `t`, residual cutoff `z t + δ₀`) from
pointwise legality at slightly lower levels. -/
theorem legalNear_of_pt {r k : ℕ} {upper : Bool} {z : (Fin r → ℝ) → ℝ}
    {T₀ : ℝ} {t : Fin r → ℝ} {l0 : ℝ} (hl0 : 0 < l0)
    (h : ∀ lam, 0 < lam → lam ≤ l0 → ∃ O ∈ 𝓝 t, ∀ t' ∈ O,
      LegalUpTo (δof (lam / 2)) k upper (T₀ - lam) (List.ofFn t') (z t + δof (lam / 2))) :
    LegalNear k upper z T₀ t := by
  intro lam hlam
  obtain ⟨O, hO, hl⟩ := h (min lam l0) (lt_min hlam hl0) (min_le_right _ _)
  exact ⟨_, δof_pos (by positivity : 0 < min lam l0 / 2), O, hO,
    fun δ hδ hδ₀ t' ht' => (hl t' ht').mono (by linarith [min_le_left lam l0]) δ hδ hδ₀⟩

theorem strictAnti_fin1 (t : Fin 1 → ℝ) : StrictAnti t := fun a b hab => by
  exact absurd hab (by rw [Subsingleton.elim a b]; exact lt_irrefl _)

theorem strictAnti_fin2 {t : Fin 2 → ℝ} (h : t 1 < t 0) : StrictAnti t := fun a b hab => by
  fin_cases a <;> fin_cases b <;> simp_all

theorem strictAnti_fin3 {t : Fin 3 → ℝ} (h1 : t 1 < t 0) (h2 : t 2 < t 1) : StrictAnti t :=
  fun a b hab => by
    fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def] ; linarith

theorem strictAnti_fin4 {t : Fin 4 → ℝ} (h1 : t 1 < t 0) (h2 : t 2 < t 1) (h3 : t 3 < t 2) :
    StrictAnti t := fun a b hab => by
  fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def] <;> linarith

theorem ρ_facts {h ρ' ε : ℝ} (hp : Params h ρ' ε) : ρ' < ρU ∧ ρU < 1 / 5 ∧ 0 < h ∧ h ≤ 1 / 1000 :=
  ⟨hp.2.2.2.2.2, by norm_num [ρU], hp.1, hp.2.1⟩

theorem eventually_close {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (hf : ContinuousAt f x) {r : ℝ} (hr : 0 < r) : ∀ᶠ y in 𝓝 x, |f y - f x| < r := by
  have := Metric.tendsto_nhds.mp hf r hr
  simpa [Real.dist_eq] using this

/-- Local legality of `T₃` near a point off the walls with strict third square. -/
theorem legal_T3_near {h ρ' : ℝ} (hρ : ρ' < ρU) (h0 : 0 < h) {k : ℕ} {upper : Bool}
    {t : Fin 3 → ℝ} (ht : t ∉ W3) {zc : (Fin 3 → ℝ) → ℝ}
    (hD : h ≤ zc t ∧ zc t ≤ t 2 ∧ t 2 < t 1 ∧ t 1 < t 0 ∧ t 0 < ρ')
    (hsqm : t 0 + t 1 + 2 * t 2 < T3v t) :
    LegalNear k upper zc (T3v t) t := by
  simp only [W3, Set.mem_union, Set.mem_ofPred_eq, not_or] at ht
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := ht
  obtain ⟨hz1, hz2, h21, h10, h0ρ⟩ := hD
  set m := T3v t - (t 0 + t 1 + 2 * t 2) with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  set c := 5 / 2 * (ρU - ρ') with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set G := min (|gap13 t|) (|gap23 t|) with hG
  have hG0 : 0 < G := lt_min (abs_pos.mpr g3) (abs_pos.mpr g4)
  set l0 := min (min (1 / 100) (h / 2)) (min c (min (m / 4) G)) with hl0d
  have hl00 : 0 < l0 :=
    lt_min (lt_min (by norm_num) (by linarith)) (lt_min hc0 (lt_min (by linarith) hG0))
  refine legalNear_of_pt hl00 fun lam hl hl0 => ?_
  have hl1 : lam ≤ 1 / 100 := hl0.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hlh : lam ≤ h / 2 := hl0.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hlc : lam ≤ c := hl0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlm : lam ≤ m / 4 := hl0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_left _ _)))
  have hlG : lam ≤ G := hl0.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
    (min_le_right _ _)))
  refine ⟨Metric.ball t (lam / 64), Metric.ball_mem_nhds t (by positivity), fun t' hb => ?_⟩
  have hc' : ∀ i, |t' i - t i| ≤ lam / 64 := fun i =>
    (coord_lt_of_mem_ball (by positivity) hb i).le
  have c0 := abs_le.mp (hc' 0)
  have c1 := abs_le.mp (hc' 1)
  have c2 := abs_le.mp (hc' 2)
  have hv3 := vCap_sub_three (t := t 0) (by linarith)
  have hvT := vCap_le_T3Cap (t 0) (t 1) (t 2)
  have hG13 : G ≤ |gap13 t| := min_le_left _ _
  have hG23 : G ≤ |gap23 t| := min_le_right _ _
  have hT3 : T3v t = T3Cap (t 0) (t 1) (t 2) := rfl
  have d : T3Data (t 0) (t 1) (t 2) (2 * (lam / 2)) := by
    rw [show 2 * (lam / 2) = lam by ring]
    refine ⟨by linarith, h21, h10, by linarith, hl, hl1, by linarith, ?_, ?_⟩
    · intro ha
      rcases lt_or_gt_of_ne g3 with hn | hn
      · unfold gap13 at hn; linarith
      · rw [abs_of_pos hn] at hG13
        unfold gap13 at hn hG13; linarith
    · intro ha
      rcases lt_or_gt_of_ne g4 with hn | hn
      · unfold gap23 at hn; linarith
      · rw [abs_of_pos hn] at hG23
        unfold gap23 at hn hG23; linarith
  have hδ := δof_le (lam := lam / 2)
  have e : List.ofFn t' = [t' 0, t' 1, t' 2] := by simp
  rw [e]
  refine (legal_T3_perturb (ts := []) d (by positivity) (by linarith) (hc' 0) (hc' 1) (hc' 2)
    (by linarith) (by simp) ?_).mono ?_
  · refine ⟨by simp only [id]; linarith, by simp only [id]; linarith,
      by simp only [id]; rw [hm] at hlm; linarith, trivial⟩
  · rw [← hT3]; linarith

/-! ## Hypotheses of `lem:marked-transfer` -/

section Hyps

variable {h ρ' ε : ℝ} (hp : Params h ρ' ε) {k : ℕ} (hk : 2 ≤ k)
include hp

theorem rootTerm_regular : (rootTerm h).Regular h where
  h_pos := hp.1
  measurable := MeasurableSet.univ
  frontier_null := by simp [rootTerm]
  mem := fun t _ => ⟨fun a => a.elim0, fun i => i.elim0⟩
  cutoff := fun _ _ => ⟨le_rfl, fun i => i.elim0⟩
  cap_lt := fun _ _ => by norm_num [rootTerm]
  walls_closed := isClosed_empty
  walls_null := measure_empty
  z_cont := continuousOn_const
  T_cont := continuousOn_const
theorem rootTerm_upper (_hk : 2 ≤ k) : (rootTerm h).UpperHyp k := by
  have hh := hp.2.1
  have h0 := hp.1
  have e : ∀ t' : Fin 0 → ℝ, List.ofFn t' = [] := fun _ => List.ofFn_zero
  refine ⟨⟨1, one_pos, fun t _ => ?_⟩, upperHypLegal_of_near _ _ fun t _ => ?_, ?_⟩
  · simp only [rootTerm, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]; linarith
  · refine legalNear_of_pt (l0 := 1 / 100) (by norm_num) fun lam hl hl0 =>
      ⟨univ, univ_mem, fun t' _ => ?_⟩
    rw [e]
    exact (legal_root (half_pos hl) (by linarith)).mono (by simp only [rootTerm]; linarith)
  · refine ⟨fun _ => 49 / 100 - 1 / 100, δof (1 / 100), δof_pos (by norm_num),
      fun t _ => ⟨?_, fun t' _ => ?_⟩⟩
    · have := δof_le (lam := 1 / 100)
      simp only [rootTerm, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      nlinarith
    · rw [e]; exact legal_root (by norm_num) le_rfl
theorem oneTerm_regular : (oneTerm h ρ').Regular h := by
  obtain ⟨hρ, hρ5, h0, hh⟩ := ρ_facts hp
  refine ⟨h0, measurableSet_oneD h ρ', frontier_oneD_null h ρ', fun t ht => ?_, fun t ht => ?_,
    fun t _ => vCap_lt _, isClosed_empty, measure_empty, continuousOn_const,
    (w_continuous_vCap.comp (continuous_apply 0)).continuousOn⟩
  · obtain ⟨h1, h2⟩ := ht
    refine ⟨strictAnti_fin1 t, fun i => ?_⟩
    rw [Subsingleton.elim i 0]; exact ⟨h1, by linarith⟩
  · obtain ⟨h1, h2⟩ := ht
    refine ⟨le_rfl, fun i => ?_⟩
    rw [Subsingleton.elim i 0]; exact h1
theorem oneTerm_lower (_hk : 2 ≤ k) : (oneTerm h ρ').LowerHyp k := by
  obtain ⟨hρ, hρ5, h0, hh⟩ := ρ_facts hp
  have hc0 : 0 < 5 / 2 * (ρU - ρ') := by linarith
  refine ⟨fun t ht _ => legalNear_of_pt (l0 := min (1 / 100) (min h (5 / 2 * (ρU - ρ'))))
    (lt_min (by norm_num) (lt_min h0 hc0))
    fun lam hl hl0 => ⟨Metric.ball t (lam / 16), Metric.ball_mem_nhds t (by positivity),
      fun t' hb => ?_⟩⟩
  have hl1 : lam ≤ 1 / 100 := hl0.trans (min_le_left _ _)
  have hlh : lam ≤ h := hl0.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlc : lam ≤ 5 / 2 * (ρU - ρ') := hl0.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc := (coord_lt_of_mem_ball (by positivity) hb 0)
  have hc' := abs_lt.mp hc
  obtain ⟨h1, h2⟩ := ht.1
  have hlip := vCap_lip (t 0) (t' 0)
  have h3 := vCap_sub_three (t := t' 0) (by linarith)
  have e : List.ofFn t' = [t' 0] := by simp
  rw [e]
  refine (legal_vCap (ts := []) (by linarith) (by linarith) (half_pos hl) (by linarith)
    ⟨?_, trivial⟩).mono ?_
  · simp only [id]; linarith
  · show vCap (t 0) - lam ≤ vCap (t' 0) - lam / 2; linarith
theorem twoTerm_regular : (twoTerm h ρ').Regular h := by
  obtain ⟨hρ, hρ5, h0, hh⟩ := ρ_facts hp
  refine ⟨h0, measurableSet_twoD h ρ', frontier_twoD_null h ρ', fun t ht => ?_, fun t ht => ?_,
    fun t _ => vCap_lt _, isClosed_empty, measure_empty, continuousOn_const,
    (w_continuous_vCap.comp (continuous_apply 0)).continuousOn⟩
  · obtain ⟨h1, h2, h3⟩ := ht
    refine ⟨strictAnti_fin2 h2, fun i => ?_⟩
    fin_cases i <;> simp <;> constructor <;> linarith
  · obtain ⟨h1, h2, h3⟩ := ht
    refine ⟨le_rfl, fun i => ?_⟩
    fin_cases i <;> simp [twoTerm] <;> linarith
theorem twoTerm_upper (_hk : 2 ≤ k) : (twoTerm h ρ').UpperHyp k := by
  obtain ⟨hρ, hρ5, h0, hh⟩ := ρ_facts hp
  set c := 5 / 2 * (ρU - ρ') with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  have e : ∀ t' : Fin 2 → ℝ, List.ofFn t' = [t' 0, t' 1] := fun t' => by simp
  have es : ∀ t' : Fin 2 → ℝ, ∑ i, t' i = t' 0 + t' 1 := fun t' => Fin.sum_univ_two _
  -- legality of `v(t₀) - λ` at marks within `λ/16` of a point of the domain
  have key : ∀ t : Fin 2 → ℝ, t ∈ twoD h ρ' → ∀ lam, 0 < lam → lam ≤ 1 / 100 → lam ≤ h →
      lam ≤ c / 4 → ∀ t' : Fin 2 → ℝ, (∀ i, |t' i - t i| ≤ lam / 16) →
      ∀ z : ℝ, LegalUpTo (δof (lam / 2)) k true (vCap (t 0) - lam) (List.ofFn t') z := by
    intro t ht lam hl hl1 hlh hlc t' hcd z
    obtain ⟨h1, h2, h3⟩ := ht
    have a0 := abs_le.mp (hcd 0)
    have a1 := abs_le.mp (hcd 1)
    have hlip := vCap_lip (t 0) (t' 0)
    have h3' := vCap_sub_three (t := t' 0) (by linarith)
    rw [e]
    refine (legal_vCap (ts := [t' 1]) (by linarith) (by linarith) (half_pos hl) (by linarith)
      ⟨?_, ?_, trivial⟩).mono ?_
    · simp only [id]; linarith
    · simp only [id]; linarith
    · show vCap (t 0) - lam ≤ vCap (t' 0) - lam / 2
      linarith [hcd 0]
  refine ⟨⟨c, hc0, fun t ht => ?_⟩, upperHypLegal_of_near _ _ fun t ht => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := ht
    have := vCap_sub_three (t := t 0) (by linarith)
    show (1 + c) * h ≤ vCap (t 0) - ∑ i, t i
    rw [es]; nlinarith
  · refine legalNear_of_pt (l0 := min (1 / 100) (min h (c / 4)))
      (lt_min (by norm_num) (lt_min h0 (by linarith)))
      fun lam hl hl0 => ⟨Metric.ball t (lam / 16), Metric.ball_mem_nhds t (by positivity),
        fun t' hb => ?_⟩
    have hl1 : lam ≤ 1 / 100 := hl0.trans (min_le_left _ _)
    have hlh : lam ≤ h := hl0.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hlc : lam ≤ c / 4 := hl0.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact key t ht.1 lam hl hl1 hlh hlc t'
      (fun i => (coord_lt_of_mem_ball (by positivity) hb i).le) _
  · set l1 := min (1 / 100) (min h (c / 4)) with hl1
    have hl10 : 0 < l1 := lt_min (by norm_num) (lt_min h0 (by linarith))
    have hl11 : l1 ≤ 1 / 100 := min_le_left _ _
    have hl1h : l1 ≤ h := (min_le_right _ _).trans (min_le_left _ _)
    have hl1c : l1 ≤ c / 4 := (min_le_right _ _).trans (min_le_right _ _)
    set cf := min (δof (l1 / 2)) (l1 / 16) with hcf
    have hcf0 : 0 < cf := lt_min (δof_pos (by positivity)) (by positivity)
    refine ⟨fun t => vCap (t 0) - l1, cf, hcf0, fun t ht => ⟨?_, fun t' ht' δ hδ hδc => ?_⟩⟩
    · obtain ⟨h1, h2, h3⟩ := ht
      have := vCap_sub_three (t := t 0) (by linarith)
      have hd : cf ≤ l1 / 16 := min_le_right _ _
      have hd0 := hcf0.le
      show (1 + cf) * h ≤ vCap (t 0) - l1 - ∑ i, t i
      rw [es]; nlinarith
    · exact key t ht l1 hl10 hl11 hl1h hl1c t'
        (fun i => ((coord_lt_of_mem_ball hcf0 (Metric.mem_ball.mpr ht') i).le.trans
          (min_le_right _ _))) _ δ hδ (hδc.trans (min_le_left _ _))
theorem threeATerm_regular : (threeATerm h ρ' ε).Regular h := by
  obtain ⟨hρ, hρ5, h0, hh⟩ := ρ_facts hp
  refine ⟨h0, (w_measurableSet_threeD h ρ').diff (measurableSet_expandSet ε), frontier_threeA_null h ρ' ε, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, isClosed_W3, volume_W3, (continuous_apply 2).continuousOn,
    fun t ht => (continuousAt_T3v ht.2).continuousWithinAt⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ht.1
    refine ⟨strictAnti_fin3 h3 h2, fun i => ?_⟩
    fin_cases i <;> simp <;> constructor <;> linarith
  · obtain ⟨h1, h2, h3, h4⟩ := ht.1
    refine ⟨h1, fun i => ?_⟩
    fin_cases i <;> simp [threeATerm] <;> linarith
  · obtain ⟨h1, h2, h3, h4⟩ := ht.1
    exact T3Cap_lt (by linarith) (by linarith)
theorem threeATerm_lower (_hk : 2 ≤ k) : (threeATerm h ρ' ε).LowerHyp k := by
  obtain ⟨hρ, hρ5, h0, hh⟩ := ρ_facts hp
  refine ⟨fun t ht hact => legal_T3_near hρ h0 ht.2 ?_ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ht.1.1
    exact ⟨h1, le_rfl, h2, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ht.1.1
    have e : ∑ i, t i = t 0 + t 1 + t 2 := Fin.sum_univ_three _
    change 2 * t 2 < T3v t - ∑ i, t i at hact
    rw [e] at hact; linarith
theorem threeBTerm_regular : (threeBTerm h ρ' ε).Regular h := by
  obtain ⟨hρ, hρ5, h0, hh⟩ := ρ_facts hp
  refine ⟨h0, (w_measurableSet_threeD h ρ').inter (measurableSet_expandSet ε), frontier_threeB_null h ρ' ε, fun t ht => ?_, fun t ht => ?_,
    fun t ht => ?_, isClosed_W3, volume_W3, continuousOn_const,
    fun t ht => (continuousAt_T3v ht.2).continuousWithinAt⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ht.1
    refine ⟨strictAnti_fin3 h3 h2, fun i => ?_⟩
    fin_cases i <;> simp <;> constructor <;> linarith
  · obtain ⟨h1, h2, h3, h4⟩ := ht.1
    refine ⟨le_rfl, fun i => ?_⟩
    fin_cases i <;> simp [threeBTerm] <;> linarith
  · obtain ⟨h1, h2, h3, h4⟩ := ht.1
    exact T3Cap_lt (by linarith) (by linarith)
theorem threeBTerm_lower (_hk : 2 ≤ k) : (threeBTerm h ρ' ε).LowerHyp k := by
  obtain ⟨hρ, hρ5, h0, hh⟩ := ρ_facts hp
  refine ⟨fun t ht _ => legal_T3_near hρ h0 ht.2 ?_ ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ht.1.1
    exact ⟨le_rfl, h1, h2, h3, h4⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ht.1.1
    have := expandSet_subset ε ht.1.2
    have hε := hp.2.2.1
    simp only [Set.mem_ofPred_eq] at this; linarith
theorem fourTerm_regular {g : FourthMark} {bs : List FourthBox} (_hbs : ∀ b ∈ bs, b.Valid)
    (hC : g.C = ⋃ b ∈ bs, b.cell)
    (hT4 : ∀ b ∈ bs, ∀ t ∈ b.cell, g.T4 t = vCap (∑ i ∈ b.I, t i)) :
    (fourTerm g bs h ρ' ε).Regular h := by
  obtain ⟨hρ, hρ5, h0, hh⟩ := ρ_facts hp
  refine ⟨h0, w_measurableSet_fourD h ρ' ε, frontier_fourD_null h ρ' ε, fun t ht => ?_,
    fun t ht => ?_, fun t ht => ?_, isClosed_W4 bs, volume_W4 bs,
    (continuous_apply 3).continuousOn,
    fun t ht => (continuousAt_T4v hC hT4 ht.2).continuousWithinAt⟩
  · obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := mem_fourD ht
    refine ⟨strictAnti_fin4 h4 h3 h2, fun i => ?_⟩
    fin_cases i <;> simp <;> constructor <;> linarith
  · obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := mem_fourD ht
    refine ⟨h1, fun i => ?_⟩
    fin_cases i <;> simp [fourTerm] <;> linarith
  · obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := mem_fourD ht
    show T4v g t < 3 / 5
    by_cases hc : t ∈ ⋃ b ∈ bs, b.cell
    · obtain ⟨b, hb, htb⟩ := Set.mem_iUnion₂.mp hc
      rw [T4v_cell hC hT4 hb htb]
      exact vCap_lt _
    · rw [T4v_off hC hT4 hc]
      exact T3Cap_lt (show (0:ℝ) ≤ t 2 by linarith) (show (0:ℝ) ≤ t 1 by linarith)

theorem fourTerm_upper {g : FourthMark} {bs : List FourthBox} (hbs : ∀ b ∈ bs, b.Valid)
    (hC : g.C = ⋃ b ∈ bs, b.cell)
    (hT4 : ∀ b ∈ bs, ∀ t ∈ b.cell, g.T4 t = vCap (∑ i ∈ b.I, t i)) (_hk : 2 ≤ k) :
    (fourTerm g bs h ρ' ε).UpperHyp k := by
  obtain ⟨hρ, hρ5, h0, hh⟩ := ρ_facts hp
  have hε := hp.2.2.1
  have es : ∀ t' : Fin 4 → ℝ, ∑ i, t' i = t' 0 + t' 1 + t' 2 + t' 3 := fun t' =>
    Fin.sum_univ_four _
  set c := 5 / 2 * (ρU - ρ') with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  set l := min (1 / 200) (min (h / 4) (min (c / 2) (ε / 2))) with hl
  have hl0 : 0 < l := lt_min (by norm_num) (lt_min (by linarith) (lt_min (by linarith) (by linarith)))
  have hl1 : l ≤ 1 / 200 := min_le_left _ _
  have hlh : l ≤ h / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hlc : l ≤ c / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hlε : l ≤ ε / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨ε, hε, fun t ht => ?_⟩, upperHypLegal_of_near _ _ fun t ht => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, hT, -⟩ := mem_fourD ht
    have := T3v_le_T4v hC hT4 hbs t
    show (1 + ε) * t 3 ≤ T4v g t - ∑ i, t i
    rw [es]; nlinarith
  · show LegalNear k true (fun t => t 3) (T4v g t) t
    by_cases hcell : t ∈ ⋃ b ∈ bs, b.cell
    · obtain ⟨b, hb, htb⟩ := Set.mem_iUnion₂.mp hcell
      rw [T4v_cell hC hT4 hb htb]
      exact legal_cell_near h0 (hbs b hb) htb
    · rw [T4v_off hC hT4 hcell]
      obtain ⟨-, h2, -⟩ := mem_fourD ht.1
      refine legalNear_of_pt hl0 fun lam hlam hll => ?_
      refine ⟨Metric.ball t (lam / 64), Metric.ball_mem_nhds t (by positivity),
        fun t' hb => ?_⟩
      have hδ := δof_le (lam := lam / 2)
      exact (legal_four_T3_perturb hρ h0 ht.1 (lam := lam / 2) (half_pos hlam) (by linarith)
        (by linarith) (by linarith) (by linarith) (by positivity) (by linarith)
        (fun i => (coord_lt_of_mem_ball (by positivity) hb i).le) (by linarith)).mono
        (by linarith)
  · set cf := min (δof l) (l / 16) with hcf
    have hcf0 : 0 < cf := lt_min (δof_pos hl0) (by positivity)
    refine ⟨fun t => T3v (init3 t) - l, cf, hcf0, fun t ht => ⟨?_, fun t' ht' δ hδ hδc => ?_⟩⟩
    · obtain ⟨h1, h2, h3, h4, h5, hT, -⟩ := mem_fourD ht
      have hd : cf ≤ l / 16 := min_le_right _ _
      have hd0 := hcf0.le
      show (1 + cf) * t 3 ≤ T3v (init3 t) - l - ∑ i, t i
      rw [es]; nlinarith
    · obtain ⟨h1, h2, -⟩ := mem_fourD ht
      exact legal_four_T3_perturb hρ h0 ht hl0 (by linarith) (by linarith) (by linarith)
        (by linarith) hcf0.le (min_le_right _ _)
        (fun i => (coord_lt_of_mem_ball hcf0 (Metric.mem_ball.mpr ht') i).le)
        (show t 3 / 2 ≤ t 2 + l / 4 by linarith) δ hδ (hδc.trans (min_le_left _ _))

end Hyps

end Goldbach1745928.V7.Upper
