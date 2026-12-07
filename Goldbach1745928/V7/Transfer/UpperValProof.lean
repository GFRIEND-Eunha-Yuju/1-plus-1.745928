import Goldbach1745928.V7.Transfer.UpperValStmt

/-!
# Upper certificate (A): proofs of `BoxValueClose` and `BadXlimLe` (sowon, for sowon2)
-/

open MeasureTheory

namespace Goldbach1745928.V7.Transfer

theorem boxValueClose_proved : BoxValueClose := by
  intro c h η₁ hc hh hη
  set S : Set (ℝ × ℝ) := (Set.Icc 0 2 ×ˢ Set.Icc (h / 2) 2) ∩ {p | p.2 ≤ p.1} with hS
  have hSc : IsCompact S :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_snd continuous_fst)
  have hpos : ∀ p ∈ S, 0 < p.2 := fun p hp => by
    have := (Set.mem_prod.mp hp.1).2.1; linarith
  set g : ℝ × ℝ → ℝ := fun p => Sieve.normConst * Sieve.vF (p.1 / p.2) / p.2 with hg
  have hd : ContinuousOn (fun p : ℝ × ℝ => p.1 / p.2) S :=
    continuous_fst.continuousOn.div continuous_snd.continuousOn fun p hp => (hpos p hp).ne'
  have hv : ContinuousOn (fun p : ℝ × ℝ => Sieve.vF (p.1 / p.2)) S :=
    Sieve.sieveProfiles_vF_vf.upper_cont.comp hd fun p hp =>
      show 1 ≤ p.1 / p.2 from (one_le_div (hpos p hp)).mpr hp.2
  have hgc : ContinuousOn g S :=
    (continuousOn_const.mul hv).div continuous_snd.continuousOn fun p hp => (hpos p hp).ne'
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp
    (hSc.uniformContinuousOn_of_continuous hgc) η₁ hη
  refine ⟨min (δ / 2) (min (h / 2) (c * h / 4)), by positivity, ?_⟩
  intro x y x' y' hy1 hy2 hx1 hx2 hdx hdy
  have m1 : min (δ / 2) (min (h / 2) (c * h / 4)) ≤ δ / 2 := min_le_left _ _
  have m2 : min (δ / 2) (min (h / 2) (c * h / 4)) ≤ h / 2 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min (δ / 2) (min (h / 2) (c * h / 4)) ≤ c * h / 4 :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ax, bx⟩ := abs_le.mp hdx
  obtain ⟨ay, byy⟩ := abs_le.mp hdy
  have hch : c * h ≤ c * y' := mul_le_mul_of_nonneg_left hy1 hc.le
  have hxy' : y' ≤ x' := by nlinarith
  have hp' : (x', y') ∈ S :=
    ⟨Set.mem_prod.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, hxy'⟩
  have hp : (x, y) ∈ S :=
    ⟨Set.mem_prod.mpr ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      show y ≤ x by nlinarith⟩
  have hdist : dist (x, y) (x', y') < δ := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt (by linarith) (by linarith)
  have := hU (x, y) hp (x', y') hp' hdist
  rw [Real.dist_eq] at this
  have := (abs_lt.mp this).2
  show g (x, y) ≤ g (x', y') + η₁
  linarith

theorem badXlimLe_proved : BadXlimLe := by
  intro r M s h hM hh hs
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hba : ∀ (j : Fin r → ℕ) i, (gridBox M j).b i - (gridBox M j).a i = 1 / M := by
    intro j i; simp only [gridBox]; field_simp; ring
  have hvol : volume (⋃ j ∈ s, (gridBox M j).set) =
      ∑ j ∈ s, ∏ i, ENNReal.ofReal ((gridBox M j).b i - (gridBox M j).a i) := by
    rw [measure_biUnion_finset (fun j _ j' _ hne => gridBox_disjoint hM hne)
      (fun j _ => (gridBox M j).measurableSet)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [EBox.set_eq_pi, Real.volume_pi_Ioc]
  rw [hvol, ENNReal.toReal_sum (fun j _ => ENNReal.prod_ne_top fun i _ => ENNReal.ofReal_ne_top),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [ENNReal.toReal_prod]
  have hnn : ∀ i, (0 : ℝ) ≤ (gridBox M j).b i - (gridBox M j).a i := fun i => by
    rw [hba]; positivity
  simp_rw [fun i => ENNReal.toReal_ofReal (hnn i)]
  rw [← Fin.prod_const r (1 / h), ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun i _ => ?_) fun i _ => ?_
  · have ha : 0 < (gridBox M j).a i := hh.trans_le (hs j hj i)
    refine Real.log_nonneg ((one_le_div ha).mpr ?_)
    have := hba j i; have : (0 : ℝ) < 1 / M := by positivity
    linarith
  · have ha : 0 < (gridBox M j).a i := hh.trans_le (hs j hj i)
    have hb : 0 ≤ (gridBox M j).b i - (gridBox M j).a i := by rw [hba]; positivity
    calc Real.log ((gridBox M j).b i / (gridBox M j).a i)
        ≤ (gridBox M j).b i / (gridBox M j).a i - 1 :=
          Real.log_le_sub_one_of_pos (div_pos (by linarith) ha)
      _ = ((gridBox M j).b i - (gridBox M j).a i) / (gridBox M j).a i := by
          field_simp
      _ ≤ ((gridBox M j).b i - (gridBox M j).a i) / h :=
          div_le_div_of_nonneg_left hb hh (hs j hj i)
      _ = 1 / h * ((gridBox M j).b i - (gridBox M j).a i) := by ring

end Goldbach1745928.V7.Transfer
