import Goldbach1745928.V7.Transfer.UpperBadStmt
import Goldbach1745928.V7.Transfer.LowerProof

/-!
# Upper certificate (A), E3 proofs (for sowon2)

* `bad_boxes_small_proved : BadBoxesSmall`: the bad boxes lie in
  `cthickening (2/M) D ∩ cthickening (2/M) Kᶜ`, which decreases to
  `closure D ∩ closure Kᶜ ⊆ (D \ K) ∪ frontier D ∪ frontier K`.
* `uniformUpperLegal_proved : UniformUpperLegalStmt`: compactness, as
  `uniformLowerLegal_of_compact`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology ENNReal Classical

namespace Goldbach1745928.V7.Transfer

/-- The thickened boundary layer. -/
noncomputable def badLayer {r : ℕ} (D K : Set (Fin r → ℝ)) (δ : ℝ) : Set (Fin r → ℝ) :=
  cthickening δ D ∩ cthickening δ Kᶜ

theorem badSel_subset_layer {r M : ℕ} (hM : 0 < M) {D K : Set (Fin r → ℝ)} :
    (⋃ j ∈ badSel M D K, (gridBox M j).set) ⊆ badLayer D K (2 / M) := by
  intro x hx
  obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp hx
  obtain ⟨hjP, ⟨y, hyB, hyD⟩, hjK⟩ := Finset.mem_filter.mp hj
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hK : ¬ ∀ t : Fin r → ℝ, (∀ i, (j i : ℝ) / M ≤ t i ∧ t i ≤ ((j i : ℝ) + 2) / M) → t ∈ K :=
    fun h => hjK (Finset.mem_filter.mpr ⟨hjP, h⟩)
  push Not at hK
  obtain ⟨t, ht, htK⟩ := hK
  have h1M : (1 : ℝ) / M ≤ 2 / M := div_le_div_of_nonneg_right (by norm_num) hM'.le
  refine ⟨mem_cthickening_of_dist_le x y _ D hyD ?_, mem_cthickening_of_dist_le x t _ Kᶜ htK ?_⟩
  · refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
    obtain ⟨a1, b1⟩ := hxj i
    obtain ⟨a2, b2⟩ := hyB i
    simp only [gridBox] at a1 b1 a2 b2
    rw [Real.dist_eq, abs_le]
    have e : ((j i : ℝ) + 1) / M = j i / M + 1 / M := by ring
    constructor <;> linarith
  · refine (dist_pi_le_iff (by positivity)).mpr fun i => ?_
    obtain ⟨a1, b1⟩ := hxj i
    obtain ⟨a2, b2⟩ := ht i
    simp only [gridBox] at a1 b1
    rw [Real.dist_eq, abs_le]
    have e : ((j i : ℝ) + 1) / M = j i / M + 1 / M := by ring
    have e2 : ((j i : ℝ) + 2) / M = j i / M + 2 / M := by ring
    constructor <;> linarith

theorem iInter_badLayer_subset {r : ℕ} (D K : Set (Fin r → ℝ)) :
    (⋂ n : ℕ, badLayer D K (1 / ((n : ℝ) + 1))) ⊆ closure D ∩ closure Kᶜ := by
  intro x hx
  have key : ∀ E : Set (Fin r → ℝ), (∀ n : ℕ, x ∈ cthickening (1 / ((n : ℝ) + 1)) E) →
      x ∈ closure E := by
    intro E hE
    rw [closure_eq_iInter_cthickening]
    refine Set.mem_iInter₂.mpr fun δ hδ => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    exact cthickening_mono hn.le E (hE n)
  exact ⟨key D fun n => (Set.mem_iInter.mp hx n).1, key Kᶜ fun n => (Set.mem_iInter.mp hx n).2⟩

theorem closure_inter_subset {r : ℕ} {D K : Set (Fin r → ℝ)} (hK : IsClosed K) :
    closure D ∩ closure Kᶜ ⊆ (D \ K) ∪ frontier D ∪ frontier K := by
  rintro x ⟨hxD, hxK⟩
  by_cases hD : x ∈ D
  · by_cases hk : x ∈ K
    · right
      rw [frontier, hK.closure_eq]
      refine ⟨hk, ?_⟩
      rw [closure_compl] at hxK
      exact hxK
    · exact Or.inl (Or.inl ⟨hD, hk⟩)
  · exact Or.inl (Or.inr ⟨hxD, fun h => hD (interior_subset h)⟩)

theorem bad_boxes_small_proved : BadBoxesSmall := by
  intro r D K h _ hD hfD hKc hfK _ ε hε
  have hbd : Bornology.IsBounded D := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin r → ℝ)) (r := 1)).subset fun t ht => ?_
    rw [mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [Real.norm_eq_abs, abs_le]
    obtain ⟨a, b⟩ := hD t ht i
    constructor <;> linarith
  set f : ℕ → Set (Fin r → ℝ) := fun n => badLayer D K (1 / ((n : ℝ) + 1)) with hf
  have hanti : Antitone f := by
    intro m n hmn
    have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact Set.inter_subset_inter (cthickening_mono this _) (cthickening_mono this _)
  have hfin : volume (f 0) ≠ ∞ :=
    ((hbd.cthickening).subset Set.inter_subset_left).measure_lt_top.ne
  have hlim := tendsto_measure_iInter_atTop (μ := volume)
    (fun n => (isClosed_cthickening.inter isClosed_cthickening).measurableSet.nullMeasurableSet)
    hanti ⟨0, hfin⟩
  have hle : volume (⋂ n, f n) < ε := by
    refine lt_of_le_of_lt (measure_mono ((iInter_badLayer_subset D K).trans
      (closure_inter_subset hKc.isClosed))) (lt_of_le_of_lt ?_ hε)
    calc volume ((D \ K) ∪ frontier D ∪ frontier K)
        ≤ volume ((D \ K) ∪ frontier D) + volume (frontier K) := measure_union_le _ _
      _ ≤ volume (D \ K) + volume (frontier D) + volume (frontier K) := by
          gcongr; exact measure_union_le _ _
      _ = volume (D \ K) := by rw [hfD, hfK, add_zero, add_zero]
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hle)).exists
  refine ⟨2 * (n + 1), fun M hM => ?_⟩
  have hM0 : 0 < M := by omega
  have hMr : (2 : ℝ) * ((n : ℝ) + 1) ≤ M := by exact_mod_cast hM
  have hδ : (2 : ℝ) / M ≤ 1 / ((n : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hM0) (by positivity)]; linarith
  refine lt_of_le_of_lt (measure_mono ((badSel_subset_layer hM0).trans ?_)) hn
  exact Set.inter_subset_inter (cthickening_mono hδ _) (cthickening_mono hδ _)

theorem uniformUpperLegal_proved : UniformUpperLegalStmt := by
  intro r k m hup K hK hsub hT hz lam hlam
  have H : ∀ t ∈ K, ∃ δ₀ > 0, ∃ ρ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t₁ ∈ K, dist t₁ t < ρ →
      ∀ t', dist t' t₁ < ρ →
        LegalLevel δ k true (m.T t₁ - lam) (List.ofFn t') (m.z t₁ - lam) := by
    intro t ht
    obtain ⟨δ₀, hδ₀, O, hO, hleg⟩ := hup.legal t (hsub ht) (lam / 2) (by linarith)
    obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.mp hO
    have hevT : ∀ᶠ s in nhdsWithin t K, m.T s < m.T t + lam / 2 :=
      (hT t ht).eventually (gt_mem_nhds (by linarith))
    have hevz : ∀ᶠ s in nhdsWithin t K, m.z s < m.z t + lam / 2 :=
      (hz t ht).eventually (gt_mem_nhds (by linarith))
    obtain ⟨ε₂, hε₂, hV⟩ := Metric.mem_nhdsWithin_iff.mp (hevT.and hevz)
    set ρ := min (ε₁ / 2) ε₂
    have hρ : 0 < ρ := lt_min (by linarith) hε₂
    refine ⟨δ₀, hδ₀, ρ, hρ, fun δ hδ hδle t₁ ht₁ hd₁ t' hd' => ?_⟩
    have hρ1 : ρ ≤ ε₁ / 2 := min_le_left _ _
    have hρ2 : ρ ≤ ε₂ := min_le_right _ _
    obtain ⟨hT1, hz1⟩ := hV ⟨Metric.mem_ball.mpr (hd₁.trans_le hρ2), ht₁⟩
    have ht'O : t' ∈ O := hball (Metric.mem_ball.mpr (by
      linarith [dist_triangle t' t₁ t]))
    exact LegalLevel.mono (by linarith)
      (LegalLevel.anti_cutoff (by linarith) (hleg δ hδ hδle t' ht'O))
  choose δf hδf ρf hρf hleg using H
  obtain ⟨s, hs⟩ := hK.elim_nhds_subcover' (fun t _ => Metric.ball t (ρf t ‹_›))
    fun t ht => Metric.ball_mem_nhds t (hρf t ht)
  obtain ⟨δ₀, hδ₀, hle⟩ := exists_pos_le_finset s (fun x => δf x.1 x.2) fun x _ => hδf x.1 x.2
  obtain ⟨ρ, hρ, hρle⟩ := exists_pos_le_finset s (fun x => ρf x.1 x.2) fun x _ => hρf x.1 x.2
  refine ⟨δ₀, hδ₀, ρ, hρ, fun δ hδ hδle t ht t' ht' => ?_⟩
  obtain ⟨x, hx, htx⟩ := Set.mem_iUnion₂.mp (hs ht)
  exact hleg x.1 x.2 δ hδ (hδle.trans (hle x hx)) t ht (Metric.mem_ball.mp htx) t'
    (ht'.trans_le (hρle x hx))

end Goldbach1745928.V7.Transfer

