import Goldbach1745928.V7.Spectral.Thm102Exc95OneE

/-!
# Lichtman (9.19) for `N ≥ 1/2` (adapted from spec2)

`e1_T_levels`: spec2's `T_levels` for `N ≥ 1`, `e1_T_point` for `1/2 ≤ N < 1`.
`e1_excS_919`: spec2's `excS_919` for `1/2 ≤ N`; the proof is spec2's with `(QNY)^ε` replaced
internally by `(2QNY)^ε ≥ 1` (costing a factor `2^ε` in the constant).
-/

noncomputable section

open Complex Finset ComplexConjugate MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.V7.Spectral

/-- spec2's `T_levels` for `1/2 ≤ N`. -/
theorem e1_T_levels {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Finset ℕ) (N Y : ℝ), 1 / 2 ≤ N → 1 ≤ Y →
      ∀ N1 : ℕ, ⌊N⌋₊ < N1 → N1 ≤ ⌊2 * N⌋₊ →
      ∑ q ∈ L, ‖∑ m ∈ Ioc ⌊N⌋₊ N1, ∑ n ∈ Ioc ⌊N⌋₊ N1,
          kloostermanSide q 1 1 (m : ℤ) (n : ℤ) (fun x => w (x * Y))‖ ≤
        C * (N * Y) ^ ε * (N * Y + N ^ 2) := by
  intro ε hε
  obtain ⟨C1, hC1, h1⟩ := T_levels hw hsupp ε hε
  obtain ⟨C2, hC2, h2'⟩ := e1_T_point hw hsupp ε hε
  refine ⟨max C1 (2 ^ (1 + ε) * C2), le_max_of_le_left hC1, fun L N Y hN hY N1 hN1 hN2 => ?_⟩
  have hN0 : 0 < N := by linarith
  have hY0 : 0 < Y := by linarith
  have hR : 0 ≤ (N * Y) ^ ε * (N * Y + N ^ 2) := by positivity
  rcases le_or_gt 1 N with h | h
  · refine (h1 L N Y h hY N1 hN1 hN2).trans ?_
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hR
  · have hf0 := e1_floor_zero h
    have hf2 := e1_floor_two hN0.le h
    have hN1' : N1 = 1 := by omega
    rw [hf0, hN1']
    refine (h2' L Y hY).trans ?_
    have hYe : Y ^ ε ≤ 2 ^ ε * (N * Y) ^ ε := by
      rw [← Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow hY0.le (by nlinarith) hε.le
    have hYl : Y ≤ 2 * (N * Y + N ^ 2) := by nlinarith
    calc C2 * Y ^ ε * Y ≤ C2 * (2 ^ ε * (N * Y) ^ ε) * (2 * (N * Y + N ^ 2)) := by gcongr
      _ = (2 ^ (1 + ε) * C2) * ((N * Y) ^ ε * (N * Y + N ^ 2)) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
      _ ≤ max C1 (2 ^ (1 + ε) * C2) * ((N * Y) ^ ε * (N * Y + N ^ 2)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hR
      _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- spec2's `excS_919` (**Lichtman (9.19)**) for `1/2 ≤ N`:
`S(Q,Y,N,1_{(N,N₁]}) ≪_ε (QNY)^ε (Q + N + Y) N`. -/
theorem e1_excS_919 {D : SpectralFamily} (hK : KuznetsovHyp D) (hKS : KimSarnakHyp D)
    (hM : MaassLS D) (hH : HoloLS D) (hE : EisLS D) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ Q N Y : ℝ, 1 ≤ Q → 1 / 2 ≤ N → 1 ≤ Y →
      ∀ N1 : ℕ, ⌊N⌋₊ < N1 → N1 ≤ ⌊2 * N⌋₊ →
        excS D Q Y N (indC ⌊N⌋₊ N1) ≤ C * (Q * N * Y) ^ ε * (Q + N + Y) * N := by
  intro ε hε
  set δ := ε / 2
  have hδ : 0 < δ := by positivity
  obtain ⟨CM0, hCM⟩ := hM δ hδ
  obtain ⟨CH0, hCH⟩ := hH δ hδ
  obtain ⟨CE0, hCE⟩ := hE δ hδ
  obtain ⟨T, hBB, hKI⟩ := hK.kuznetsov
  obtain ⟨w, hw, hwsupp, -, Y0, hY0, c, hc, sgn, hsgn, hlow⟩ := hBB.exceptionalLower
  obtain ⟨B, hB⟩ := besselBump_scale hw hwsupp
  obtain ⟨Cr0, hCr⟩ := hBB.real B
  obtain ⟨Cv0, hCv⟩ := hBB.veryLarge B
  obtain ⟨CT, hCT, hTl⟩ := e1_T_levels hw hwsupp δ hδ
  obtain ⟨CL, hCL⟩ := excS_LS hKS hM ε hε
  set CM := max CM0 0
  set CH := max CH0 0
  set CE := max CE0 0
  set Cr := max Cr0 0
  set Cv := max Cv0 0
  have hCM0 : 0 ≤ CM := le_max_right _ _
  have hCH0 : 0 ≤ CH := le_max_right _ _
  have hCE0 : 0 ≤ CE := le_max_right _ _
  have hCr0 : 0 ≤ Cr := le_max_right _ _
  have hCv0 : 0 ≤ Cv := le_max_right _ _
  have hmax : ∀ {C0 : ℝ} {x : ℝ}, 0 ≤ x → C0 * x ≤ max C0 0 * x := fun hx =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  set Yt := max 2 (1 / Y0)
  have hYt : 1 ≤ Yt := le_trans (by norm_num) (le_max_left _ _)
  set K1 := (Cr * (1 + 1 / δ) + 34 * Cv) * (CM + 4 * CH + CE)
  have hK1 : 0 ≤ K1 := by positivity
  refine ⟨(CT / c + 32 * K1 / c + 2 * max CL 0 * Yt) * 2 ^ ε, ?_⟩
  intro Q N Y hQ hN hY N1 h1 h2
  suffices key : excS D Q Y N (indC ⌊N⌋₊ N1) ≤
      (CT / c + 32 * K1 / c + 2 * max CL 0 * Yt) * (Q * (2 * N) * Y) ^ ε * (Q + N + Y) * N by
    refine key.trans (le_of_eq ?_)
    rw [show Q * (2 * N) * Y = 2 * (Q * N * Y) by ring,
      Real.mul_rpow (by norm_num) (by have : 0 < N := (by linarith); positivity)]
    ring
  have hQ0 : 0 < Q := by linarith
  have hN0 : 0 < N := by linarith
  have hY0' : 0 < Y := by linarith
  set P := (Q * (2 * N) * Y) ^ ε
  have hNY1 : 1 ≤ 2 * N * Y := by nlinarith
  have hP1 : 1 ≤ P := Real.one_le_rpow (by nlinarith) hε.le
  have hPNY2 : (2 * N * Y) ^ δ ≤ P := by
    calc (2 * N * Y) ^ δ ≤ (2 * N * Y) ^ ε :=
          Real.rpow_le_rpow_of_exponent_le hNY1 (by simp [δ]; linarith)
      _ ≤ P := by
        apply Real.rpow_le_rpow (by positivity) _ hε.le
        nlinarith
  have hPNY : (N * Y) ^ δ ≤ P :=
    (Real.rpow_le_rpow (by positivity) (by nlinarith) hδ.le).trans hPNY2
  set b := indC ⌊N⌋₊ N1
  have hl2 := e1_l2_indC hN h2
  have hl20 : 0 ≤ ∑ n ∈ dyadic N, ‖b n‖ ^ 2 := by positivity
  have hRHS0 : 0 ≤ (Q + N + Y) * N := by positivity
  by_cases hcase : Yt ≤ Y
  · have hY2 : 2 ≤ Y := (le_max_left _ _).trans hcase
    have hYY0 : 1 / Y ≤ Y0 := by
      rw [div_le_iff₀ hY0']
      have := (le_max_right 2 (1 / Y0)).trans hcase
      rw [div_le_iff₀ hY0] at this; linarith
    have hper : ∀ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, ∑' j, excTerm (D q) Y N b j ≤
        (‖∑ m ∈ Ioc ⌊N⌋₊ N1, ∑ n ∈ Ioc ⌊N⌋₊ N1,
            kloostermanSide q 1 1 (m : ℤ) (n : ℤ) (fun x => w (x * Y))‖ +
          (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE) *
            (1 + N ^ (1 + δ) / Q) * (2 * N)) / c := by
      intro q hq
      obtain ⟨hq1, hqQ⟩ := mem_levels hQ0.le hq
      have hL := e1_level_919 hKS hKI hw hwsupp hc hsgn hlow hB (fun X hX f hf => by
          obtain ⟨ha, hb⟩ := hCr X hX f hf
          refine ⟨fun r => ⟨(ha r).1.trans ?_, (ha r).2.trans ?_⟩, fun ℓ hℓ => (hb ℓ hℓ).trans ?_⟩ <;>
          · rw [mul_div_assoc, mul_div_assoc]; exact hmax (by positivity))
        (fun X hX f hf => by
          obtain ⟨ha, hb⟩ := hCv X hX f hf
          refine ⟨fun r hr => ⟨(ha r hr).1.trans (hmax (by positivity)),
            (ha r hr).2.trans (hmax (by positivity))⟩,
            fun ℓ hℓ => (hb ℓ hℓ).trans (hmax (by positivity))⟩)
        hCr0 hCv0 hCM0 hCH0 hCE0
        (fun q σ μ hc K hK N hN a F => (hCM q σ μ hc K hK N hN a F).trans (weak_max_le
          (by have := (lichtmanCusp_facts hc).2.1; rw [this]; positivity) (by positivity)))
        (fun q σ μ hc K hK N hN a G => (hCH q σ μ hc K hK N hN a G).trans (weak_max_le
          (by have := (lichtmanCusp_facts hc).2.1; rw [this]; positivity) (by positivity)))
        (fun q σ μ hc K hK N hN a => (hCE q σ μ hc K hK N hN a).trans
          (ENNReal.ofReal_le_ofReal (weak_max_le
            (by have := (lichtmanCusp_facts hc).2.1; rw [this]; positivity) (by positivity))))
        hq1 hY2 hYY0 hN b (excTerm_summable hKS hM hq1 hY N (by linarith) b)
      refine hL.trans (div_le_div_of_nonneg_right ?_ hc.le)
      rw [bilin_indC h2]
      refine add_le_add ((le_abs_self _).trans (abs_sgn_re_le hsgn _)) ?_
      have hlog : 0 ≤ Real.log Y := Real.log_nonneg hY
      have hV : 1 / (q : ℝ) * N ^ (1 + δ) ≤ N ^ (1 + δ) / Q := by
        rw [one_div_mul_eq_div]
        exact div_le_div_of_nonneg_left (by positivity) hQ0 hqQ.le
      gcongr
    have hT := hTl (Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊) N Y hN hY N1 h1 h2
    set R := (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE) *
      (1 + N ^ (1 + δ) / Q) * (2 * N)
    unfold excS
    refine (Finset.sum_le_sum hper).trans ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcard := card_levels (Q := Q) hQ0.le
    have hR0 : 0 ≤ R := by
      have : 0 ≤ Real.log Y := Real.log_nonneg hY
      positivity
    have hYd : 1 ≤ Y ^ δ := Real.one_le_rpow hY hδ.le
    have hNd : 1 ≤ (2 * N) ^ δ := Real.one_le_rpow (by linarith) hδ.le
    have hNd2 : N ^ δ ≤ (2 * N) ^ δ := Real.rpow_le_rpow hN0.le (by linarith) hδ.le
    have hlogY : 1 + Real.log Y ≤ (1 + 1 / δ) * Y ^ δ := by
      have := Real.log_le_rpow_div hY0'.le hδ
      rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
    have hA : Cr * (1 + Real.log Y) + 34 * Cv ≤ (Cr * (1 + 1 / δ) + 34 * Cv) * Y ^ δ := by
      have := mul_le_mul_of_nonneg_left hlogY hCr0
      nlinarith [mul_le_mul_of_nonneg_left hYd hCv0]
    have hQN : Q * (1 + N ^ (1 + δ) / Q) ≤ (2 * N) ^ δ * (Q + N) := by
      rw [mul_add, mul_one, mul_div_cancel₀ _ hQ0.ne', Real.rpow_add hN0, Real.rpow_one]
      nlinarith
    have hcR : ((Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊).card : ℝ) * R ≤ 32 * K1 * (P * ((Q + N + Y) * N)) := by
      calc ((Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊).card : ℝ) * R ≤ 16 * Q * R :=
            mul_le_mul_of_nonneg_right hcard hR0
        _ = 32 * (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE) *
              (Q * (1 + N ^ (1 + δ) / Q)) * N := by simp only [R]; ring
        _ ≤ 32 * ((Cr * (1 + 1 / δ) + 34 * Cv) * Y ^ δ) * (CM + 4 * CH + CE) *
              ((2 * N) ^ δ * (Q + N)) * N := by gcongr
        _ = 32 * K1 * ((2 * N * Y) ^ δ * ((Q + N) * N)) := by
              rw [Real.mul_rpow (by positivity) hY0'.le]; simp only [K1]; ring
        _ ≤ 32 * K1 * (P * ((Q + N + Y) * N)) := by
              have : (Q + N) * N ≤ (Q + N + Y) * N := by nlinarith
              have := mul_le_mul hPNY2 this (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left this (by positivity)
    have hTT : ∑ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, ‖∑ m ∈ Ioc ⌊N⌋₊ N1, ∑ n ∈ Ioc ⌊N⌋₊ N1,
        kloostermanSide q 1 1 (m : ℤ) (n : ℤ) (fun x => w (x * Y))‖ ≤ CT * (P * ((Q + N + Y) * N)) := by
      refine hT.trans ?_
      rw [mul_assoc]
      gcongr
      nlinarith
    rw [div_le_iff₀ hc]
    have h3 : 0 ≤ 2 * max CL 0 * Yt * P * (Q + N + Y) * N * c := by
      have := le_max_right CL 0; positivity
    calc _ ≤ CT * (P * ((Q + N + Y) * N)) + 32 * K1 * (P * ((Q + N + Y) * N)) := add_le_add hTT hcR
      _ = (CT / c + 32 * K1 / c) * P * (Q + N + Y) * N * c := by field_simp
      _ ≤ _ := by nlinarith
  · push Not at hcase
    have hL := hCL Q N Y hQ (by linarith) hY b
    have hY7 : Y ^ (7 / 32 : ℝ) ≤ Yt := by
      calc Y ^ (7 / 32 : ℝ) ≤ Y := by
            have := Real.rpow_le_rpow_of_exponent_le hY (by norm_num : (7 / 32 : ℝ) ≤ 1)
            rwa [Real.rpow_one] at this
        _ ≤ Yt := hcase.le
    have hNe : N ^ ε ≤ P := by
      apply Real.rpow_le_rpow hN0.le _ hε.le
      nlinarith [mul_le_mul hQ hY zero_le_one (by linarith)]
    have hQN : Q + N ^ (1 + ε) ≤ P * (Q + N + Y) := by
      rw [Real.rpow_add hN0, Real.rpow_one]
      nlinarith
    have hCL0 := le_max_right CL 0
    calc excS D Q Y N b ≤ CL * Y ^ (7 / 32 : ℝ) * (Q + N ^ (1 + ε)) * l2sq N b := hL
      _ ≤ max CL 0 * Y ^ (7 / 32 : ℝ) * (Q + N ^ (1 + ε)) * l2sq N b := by
          have : 0 ≤ Y ^ (7 / 32 : ℝ) * (Q + N ^ (1 + ε)) * l2sq N b := by
            unfold l2sq; positivity
          nlinarith [le_max_left CL 0]
      _ ≤ max CL 0 * Yt * (P * (Q + N + Y)) * (2 * N) := by
          unfold l2sq; gcongr
      _ = 2 * max CL 0 * Yt * P * (Q + N + Y) * N := by ring
      _ ≤ _ := by
          have : 0 ≤ (CT / c + 32 * K1 / c) * P * (Q + N + Y) * N := by positivity
          nlinarith

end Goldbach1745928.V7.Spectral
