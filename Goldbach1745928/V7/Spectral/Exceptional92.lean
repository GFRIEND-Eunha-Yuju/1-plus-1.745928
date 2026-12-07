import Goldbach1745928.V7.Spectral.Exceptional92Sums
import Goldbach1745928.V7.Spectral.ExceptionalUpper
import Goldbach1745928.V7.Spectral.ExceptionalSep

/-!
# Lichtman Lemma 9.2 (DI Lemma 8.1), the form used in (9.22) (owner: spec2)

For `a_n = 1_{(⌊N⌋, N₁]}` and `Y ≥ Y_t`:
`S(Q,Y,N) ≤ C·Bnd + C(1 + log Y)(Q + N^{1+ε} + YN/Q)N`,
whenever `Bnd` bounds the twisted sums `∑_{c∈S} ∑_j Y^{2t_j}|∑ n^{iτ}ρ_{j∞}(n)|² ≤ (1+τ²)Bnd`
over the switched levels `c ∈ S = exc92S Q Y N N₁` (`c ≍ YN/Q`).
-/

noncomputable section

open Complex Finset MeasureTheory ComplexConjugate

namespace Goldbach1745928.V7.Spectral

lemma l2_indC' {N : ℝ} (hN : 1 ≤ N) {N1 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊) :
    0 ≤ ∑ n ∈ dyadic N, ‖indC ⌊N⌋₊ N1 n‖ ^ 2 ∧ ∑ n ∈ dyadic N, ‖indC ⌊N⌋₊ N1 n‖ ^ 2 ≤ 2 * N :=
  ⟨by positivity, l2_indC hN h2⟩

/-- Final arithmetic of Lemma 9.2. -/
lemma lemma92_arith {K2 A c K1 K1' L Q N Y X Bnd l2 SR SG : ℝ} (hK2 : 0 ≤ K2) (_hA : 0 ≤ A)
    (hc : 0 < c) (hK1 : 0 ≤ K1) (hK1' : 0 ≤ K1') (hL : 1 ≤ L) (hQ : 0 < Q) (hN : 1 ≤ N)
    (hY : 0 < Y) (hX : 0 ≤ X) (hB : 0 ≤ Bnd) (hl2 : l2 ≤ 2 * N) (hl20 : 0 ≤ l2)
    (hSR : SR ≤ (K1' * L) * (8 * Real.pi * Real.exp 1 * Y * N / Q + 8 * Real.exp 5 * X))
    (hSG : SG ≤ Real.exp 4 * Q * ((K1 * L) * (1 + Real.exp 1 * X / Q) * l2)) :
    (K2 * (4 * A * L * Bnd + 8 * N * SR) + SG) / c ≤
      max (4 * K2 * A / c) ((64 * Real.pi * Real.exp 5 * K2 * K1' + 2 * Real.exp 5 * K1) / c) *
          L * Bnd +
        max (4 * K2 * A / c) ((64 * Real.pi * Real.exp 5 * K2 * K1' + 2 * Real.exp 5 * K1) / c) *
          L * (Q + X + Y * N / Q) * N := by
  set C1 := 4 * K2 * A / c
  set C2 := (64 * Real.pi * Real.exp 5 * K2 * K1' + 2 * Real.exp 5 * K1) / c
  have he1 : Real.exp 1 ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
  have he5 : Real.exp 5 = Real.exp 1 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
  have he4 : 0 < Real.exp 4 := Real.exp_pos 4
  have hpi := Real.pi_pos
  have hYNQ : 0 ≤ Y * N / Q := by positivity
  have hN0 : 0 ≤ N := by linarith
  -- bound for SR term
  have h1 : 8 * N * SR ≤ 64 * Real.pi * Real.exp 5 * K1' * L * (Y * N / Q + X) * N := by
    have hpe : 8 * Real.pi * Real.exp 1 * Y * N / Q ≤ 8 * Real.pi * Real.exp 5 * (Y * N / Q) := by
      rw [show 8 * Real.pi * Real.exp 1 * Y * N / Q = 8 * Real.pi * Real.exp 1 * (Y * N / Q) by
        ring]
      gcongr
    have h8 : 8 * Real.exp 5 * X ≤ 8 * Real.pi * Real.exp 5 * X := by
      have : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
      have : 0 ≤ Real.exp 5 * X := by positivity
      nlinarith
    have := mul_le_mul_of_nonneg_left hSR (by positivity : 0 ≤ 8 * N)
    have h9 : 8 * N * ((K1' * L) * (8 * Real.pi * Real.exp 1 * Y * N / Q + 8 * Real.exp 5 * X)) ≤
        8 * N * ((K1' * L) * (8 * Real.pi * Real.exp 5 * (Y * N / Q) +
          8 * Real.pi * Real.exp 5 * X)) := by gcongr
    nlinarith
  have h2 : SG ≤ 2 * Real.exp 5 * K1 * L * (Q + X) * N := by
    refine hSG.trans ?_
    have e : Real.exp 4 * Q * (1 + Real.exp 1 * X / Q) = Real.exp 4 * Q + Real.exp 5 * X := by
      rw [he5]; field_simp
    have h3 : Real.exp 4 * Q * ((K1 * L) * (1 + Real.exp 1 * X / Q) * l2) =
        (K1 * L) * (Real.exp 4 * Q + Real.exp 5 * X) * l2 := by rw [← e]; ring
    rw [h3]
    have h4 : Real.exp 4 * Q + Real.exp 5 * X ≤ Real.exp 5 * (Q + X) := by
      have : Real.exp 4 ≤ Real.exp 5 := Real.exp_le_exp.mpr (by norm_num)
      nlinarith
    have hKL : 0 ≤ K1 * L := by nlinarith
    calc (K1 * L) * (Real.exp 4 * Q + Real.exp 5 * X) * l2
        ≤ (K1 * L) * (Real.exp 5 * (Q + X)) * (2 * N) := by gcongr
      _ = _ := by ring
  have hC1 : C1 ≤ max C1 C2 := le_max_left _ _
  have hC2 : C2 ≤ max C1 C2 := le_max_right _ _
  have hmain : (K2 * (4 * A * L * Bnd + 8 * N * SR) + SG) / c ≤
      C1 * L * Bnd + C2 * L * (Q + X + Y * N / Q) * N := by
    rw [div_le_iff₀ hc]
    have e1 : C1 * c = 4 * K2 * A := div_mul_cancel₀ _ hc.ne'
    have e2 : C2 * c = 64 * Real.pi * Real.exp 5 * K2 * K1' + 2 * Real.exp 5 * K1 :=
      div_mul_cancel₀ _ hc.ne'
    rw [show (C1 * L * Bnd + C2 * L * (Q + X + Y * N / Q) * N) * c =
      L * Bnd * (C1 * c) + L * (Q + X + Y * N / Q) * N * (C2 * c) by ring, e1, e2]
    have hk := mul_le_mul_of_nonneg_left h1 hK2
    have hP : 0 ≤ L * N := by nlinarith
    have hq1 : 0 ≤ Real.exp 5 * K1 * L * N * (Y * N / Q) := by positivity
    have hq2 : 0 ≤ K2 * K1' * L * N * Q * (Real.pi * Real.exp 5) := by positivity
    nlinarith
  refine hmain.trans ?_
  have hR : 0 ≤ L * (Q + X + Y * N / Q) * N := by positivity
  have := mul_le_mul_of_nonneg_right hC1 (by positivity : 0 ≤ L * Bnd)
  have := mul_le_mul_of_nonneg_right hC2 hR
  nlinarith

/-- The exceptional Bessel bound (8.7) at `X = 1/Y`, `Y ≥ 2`, with the factor `1 + log Y`
(`BesselBounds.exceptional` carries a factor `1 + |log X|`). -/
lemma exc_bound_at {T : BesselTransforms} {B Cb : ℝ}
    (hCb : ∀ X : ℝ, 0 < X → ∀ f, BesselBumpClass B X f → ∀ t : ℝ, 0 < t → t < 1 / 2 →
      ‖T.hat f (t * I)‖ ≤ Cb * (1 + X ^ (-2 * t)) * (1 + |Real.log X|) / (1 + X) ∧
      ‖T.check f (t * I)‖ ≤ Cb * (1 + X ^ (-2 * t)) * (1 + |Real.log X|) / (1 + X))
    {Y : ℝ} (hY : 2 ≤ Y) : ∀ f, BesselBumpClass B (1 / Y) f → ∀ t : ℝ, 0 < t → t < 1 / 2 →
      ‖T.hat f (t * I)‖ ≤ Cb * (1 + Real.log Y) * (1 + (1 / Y) ^ (-2 * t)) / (1 + 1 / Y) := by
  intro f hf t ht0 ht
  have h := (hCb (1 / Y) (by positivity) f hf t ht0 ht).1
  have hl : |Real.log (1 / Y)| = Real.log Y := by
    rw [one_div, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg (by linarith))]
  rw [hl] at h
  refine h.trans (le_of_eq ?_)
  ring

set_option maxHeartbeats 4000000 in
/-- **Lichtman Lemma 9.2** for `a_n = 1_{(N,N₁]}`, in the form used for (9.22). -/
theorem excS_lemma92 {D : SpectralFamily} (hK : KuznetsovHyp D) (hKS : KimSarnakHyp D)
    (hM : MaassLS D) (hH : HoloLS D) (hE : EisLS D) :
    ∀ ε : ℝ, 0 < ε → ∃ C Yt : ℝ, 2 ≤ Yt ∧ ∀ Q N Y : ℝ, 1 ≤ Q → 1 ≤ N → Yt ≤ Y →
      ∀ N1 : ℕ, N1 ≤ ⌊2 * N⌋₊ → ∀ Bnd : ℝ,
        (∀ τ : ℝ, ∑ c ∈ exc92S Q Y N N1, ∑' j, excTerm (D c) Y N (twc N N1 τ) j ≤
          (1 + τ ^ 2) * Bnd) →
        excS D Q Y N (indC ⌊N⌋₊ N1) ≤
          C * (1 + Real.log Y) * Bnd + C * (1 + Real.log Y) * (Q + N ^ (1 + ε) + Y * N / Q) * N := by
  intro ε hε
  obtain ⟨CM0, hCM⟩ := hM ε hε
  obtain ⟨CH0, hCH⟩ := hH ε hε
  obtain ⟨CE0, hCE⟩ := hE ε hε
  obtain ⟨T, hBB, hKI⟩ := hK.kuznetsov
  obtain ⟨w, hw, hwsupp, -, Y0, hY0, c, hc, sgn, hsgn, hlow⟩ := hBB.exceptionalLower
  obtain ⟨B, hB⟩ := besselBump_scale hw hwsupp
  obtain ⟨Cr0, hCr⟩ := hBB.real B
  obtain ⟨Cv0, hCv⟩ := hBB.veryLarge B
  have hws : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hwsupp
  obtain ⟨D0, -, hD0⟩ := iteratedDeriv_bdd hw hws 0
  obtain ⟨D1, -, hD1⟩ := iteratedDeriv_bdd hw hws 1
  obtain ⟨D2, -, hD2⟩ := iteratedDeriv_bdd hw hws 2
  have hD0' := (norm_nonneg _).trans (hD0 0)
  have hD1' := (norm_nonneg _).trans (hD1 0)
  have hD2' := (norm_nonneg _).trans (hD2 0)
  set Cw := D0 + D1 + D2
  have hCw : ∀ j : ℕ, j ≤ 2 → ∀ y, ‖iteratedDeriv j w y‖ ≤ Cw := by
    intro j hj y
    interval_cases j
    · linarith [hD0 y]
    · linarith [hD1 y]
    · linarith [hD2 y]
  obtain ⟨Cb0, hCb⟩ := hBB.exceptional (2 * Cw)
  obtain ⟨Cr20, hCr2⟩ := hBB.real (2 * Cw)
  obtain ⟨Cv20, hCv2⟩ := hBB.veryLarge (2 * Cw)
  obtain ⟨g, hg, hgc, hg01, hg1, hg0⟩ := level_weight
  obtain ⟨V, hVc, hVi, hV⟩ := sep_repr (g := fun u => ((g u : ℝ) : ℂ))
    (hgc.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp hg)
  set CM := max CM0 0
  set CH := max CH0 0
  set CE := max CE0 0
  set Cr := max Cr0 0
  set Cv := max Cv0 0
  set Cr2 := max Cr20 0
  set Cv2 := max Cv20 0
  set Cb := max Cb0 0
  have hCM0 : 0 ≤ CM := le_max_right _ _
  have hCH0 : 0 ≤ CH := le_max_right _ _
  have hCE0 : 0 ≤ CE := le_max_right _ _
  have hCr0 : 0 ≤ Cr := le_max_right _ _
  have hCv0 : 0 ≤ Cv := le_max_right _ _
  have hCr20 : 0 ≤ Cr2 := le_max_right _ _
  have hCv20 : 0 ≤ Cv2 := le_max_right _ _
  have hCb0 : 0 ≤ Cb := le_max_right _ _
  have hmax : ∀ {C0 : ℝ} {x : ℝ}, 0 ≤ x → C0 * x ≤ max C0 0 * x := fun hx =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  have hCM' : ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
            ‖∑ n ∈ dyadic N, a n * (D q).ρ j σ n‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
          CM * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2 :=
    fun q σ μ hc K hK N hN a F => (hCM q σ μ hc K hK N hN a F).trans (weak_max_le
      (by have := (lichtmanCusp_facts hc).2.1; rw [this]; positivity) (by positivity))
  have hCH' : ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∀ G : Finset (Σ k : ℕ, Fin ((D q).holoDim k)),
        ∑ p ∈ G.filter (fun p => Even p.1 ∧ 2 ≤ p.1 ∧ (p.1 : ℝ) ≤ K),
            ((p.1 - 1).factorial : ℝ) / (4 * Real.pi) ^ (p.1 - 1) *
              ‖∑ n ∈ dyadic N, a n * holoCoef (D q) σ p n‖ ^ 2 ≤
          CH * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2 :=
    fun q σ μ hc K hK N hN a G => (hCH q σ μ hc K hK N hN a G).trans (weak_max_le
      (by have := (lichtmanCusp_facts hc).2.1; rw [this]; positivity) (by positivity))
  have hCE' : ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
        ∑ c, ∫⁻ r in Set.Icc (-K) K,
            ENNReal.ofReal (‖∑ n ∈ dyadic N, a n * (D q).eis c σ n r‖ ^ 2) ≤
          ENNReal.ofReal (CE * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2) :=
    fun q σ μ hc K hK N hN a => (hCE q σ μ hc K hK N hN a).trans
      (ENNReal.ofReal_le_ofReal (weak_max_le
        (by have := (lichtmanCusp_facts hc).2.1; rw [this]; positivity) (by positivity)))
  set Yt := max 2 (1 / Y0)
  set K2 := sepConst2 V
  have hK2 : 0 ≤ K2 := integral_nonneg fun ξ => by positivity
  set A := 4 * Cb
  set K1 := (Cr + 34 * Cv) * (CM + 4 * CH + CE)
  set K1' := (Cr2 + 34 * Cv2) * (CM + 4 * CH + CE)
  refine ⟨max (4 * K2 * A / c) ((64 * Real.pi * Real.exp 5 * K2 * K1' +
    2 * Real.exp 5 * K1) / c), Yt, le_max_left _ _, ?_⟩
  intro Q N Y hQ hN hYt N1 h2 Bnd hBnd
  have hQ0 : 0 < Q := by linarith
  have hY2 : 2 ≤ Y := (le_max_left _ _).trans hYt
  have hY0' : 0 < Y := by linarith
  have hYY0 : 1 / Y ≤ Y0 := by
    rw [div_le_iff₀ hY0']
    have := (le_max_right 2 (1 / Y0)).trans hYt
    rw [div_le_iff₀ hY0] at this; linarith
  set L := 1 + Real.log Y
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hL : 1 ≤ L := by simp only [L]; linarith
  set b := indC ⌊N⌋₊ N1
  set l2 := ∑ n ∈ dyadic N, ‖b n‖ ^ 2
  obtain ⟨hl20, hl2⟩ := l2_indC' hN h2
  set X := N ^ (1 + ε)
  have hX : 0 ≤ X := by positivity
  set Kr1 := (Cr * (1 + Real.log Y) + 34 * Cv) * (CM + 4 * CH + CE)
  set Kr2 := (Cr2 * (1 + Real.log Y) + 34 * Cv2) * (CM + 4 * CH + CE)
  have hS : 0 ≤ CM + 4 * CH + CE := by positivity
  have hKr1 : Kr1 ≤ K1 * L := by
    simp only [Kr1, K1, L]
    have : Cr * (1 + Real.log Y) + 34 * Cv ≤ (Cr + 34 * Cv) * (1 + Real.log Y) := by
      nlinarith [mul_nonneg hCv0 hlogY]
    nlinarith [mul_le_mul_of_nonneg_right this hS]
  have hKr2 : Kr2 ≤ K1' * L := by
    simp only [Kr2, K1', L]
    have : Cr2 * (1 + Real.log Y) + 34 * Cv2 ≤ (Cr2 + 34 * Cv2) * (1 + Real.log Y) := by
      nlinarith [mul_nonneg hCv20 hlogY]
    nlinarith [mul_le_mul_of_nonneg_right this hS]
  have hKr10 : 0 ≤ Kr1 := by positivity
  have hKr20 : 0 ≤ Kr2 := by positivity
  have hsum : ∀ c, 1 ≤ c → ∀ x : ℕ → ℂ, Summable (excTerm (D c) Y N x) :=
    fun c hc x => excTerm_summable hKS hM hc (by linarith) N (by linarith) x
  have hlowq : ∀ q, 1 ≤ q → ∑' j, excTerm (D q) Y N b j ≤
      (sgn * (∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (b m) * b n *
          kloostermanSide q 1 1 m n (fun x => w (x * Y))).re +
        Kr1 * (1 + 1 / q * X) * l2) / c := by
    intro q hq1
    exact level_919 hKS hKI hw hwsupp hc hsgn hlow hB (fun X hX f hf => by
        obtain ⟨ha, hb⟩ := hCr X hX f hf
        refine ⟨fun r => ⟨(ha r).1.trans ?_, (ha r).2.trans ?_⟩, fun ℓ hℓ => (hb ℓ hℓ).trans ?_⟩ <;>
        · rw [mul_div_assoc, mul_div_assoc]; exact hmax (by positivity))
      (fun X hX f hf => by
        obtain ⟨ha, hb⟩ := hCv X hX f hf
        refine ⟨fun r hr => ⟨(ha r hr).1.trans (hmax (by positivity)),
          (ha r hr).2.trans (hmax (by positivity))⟩,
          fun ℓ hℓ => (hb ℓ hℓ).trans (hmax (by positivity))⟩)
      hCr0 hCv0 hCM0 hCH0 hCE0 hCM' hCH' hCE' hq1 hY2 hYY0 hN b (hsum q hq1 b)
  have hLU : ∀ c, 1 ≤ c → ∀ φ, KuzTest φ → BesselBumpClass (2 * Cw) (1 / Y) φ →
      ∀ x : ℕ → ℂ,
      ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (x m) * x n * kloostermanSide c 1 1 m n φ‖ ≤
        A * L * ∑' j, excTerm (D c) Y N x j + Kr2 * (1 + 1 / c * X) *
          ∑ n ∈ dyadic N, ‖x n‖ ^ 2 := by
    intro c hc1 φ hφK hφB x
    refine (level_upper hKS hKI (Cb := Cb * L)
      (fun f hf t ht0 ht => (exc_bound_at hCb hY2 f hf t ht0 ht).trans (by
        have hA : 0 ≤ 1 + (1 / Y) ^ (-2 * t) := by positivity
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left Cb0 0) (by linarith : (0 : ℝ) ≤ L)) hA)
          (by positivity)))
      (fun X hX f hf => by
        obtain ⟨ha, hb⟩ := hCr2 X hX f hf
        refine ⟨fun r => ⟨(ha r).1.trans ?_, (ha r).2.trans ?_⟩, fun ℓ hℓ => (hb ℓ hℓ).trans ?_⟩ <;>
        · rw [mul_div_assoc, mul_div_assoc]; exact hmax (by positivity))
      (fun X hX f hf => by
        obtain ⟨ha, hb⟩ := hCv2 X hX f hf
        refine ⟨fun r hr => ⟨(ha r hr).1.trans (hmax (by positivity)),
          (ha r hr).2.trans (hmax (by positivity))⟩,
          fun ℓ hℓ => (hb ℓ hℓ).trans (hmax (by positivity))⟩)
      (by positivity) hCr20 hCv20 hCM0 hCH0 hCE0 hCM' hCH' hCE' hc1 hY2 hN φ hφK hφB x
      (hsum c hc1 x)).trans (le_of_eq (by simp only [A]; ring))
  have habs := excS_92_abs hw hwsupp hCw hg01 hg1 hg0 hVc hVi hV hY0' hQ hN h2 hc hsgn
    (by positivity : 0 ≤ A * L) (fun q => Kr1 * (1 + 1 / (q : ℝ) * X) * l2)
    (fun c => Kr2 * (1 + 1 / (c : ℝ) * X)) (fun c _ => by positivity) hlowq hLU hsum hBnd
  have hB0 : 0 ≤ Bnd := by
    have := hBnd 0
    have h0 : 0 ≤ ∑ c ∈ exc92S Q Y N N1, ∑' j, excTerm (D c) Y N (twc N N1 0) j :=
      Finset.sum_nonneg fun c _ => tsum_nonneg fun j => excTerm_nonneg _ hY0'.le N _ j
    linarith
  have hSR := S_sum_le hQ0 hY0' hN h2 hKr20 hX
  have hSG := weight_sum_le hg01 hg0 hQ0 (exc92L Q Y N1) hKr10 hX hl20
  refine habs.trans ?_
  have := lemma92_arith hK2 (by positivity : 0 ≤ A) hc (by positivity : 0 ≤ K1)
    (by positivity : 0 ≤ K1') hL hQ0 hN hY0' hX hB0 hl2 hl20
    (hSR.trans (by gcongr)) (hSG.trans (by gcongr))
  rw [show 4 * (A * L) * Bnd = 4 * A * L * Bnd by ring]
  refine this.trans (le_of_eq ?_)
  ring

end Goldbach1745928.V7.Spectral
