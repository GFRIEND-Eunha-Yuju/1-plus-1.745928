import Goldbach1745928.V7.Spectral.Thm102EisLS
import Goldbach1745928.V7.Spectral.Thm102Tw

/-!
# Spectral layer, Theorem 10.2: Eisenstein part of a block (owner: yuju)

Plan step (d5d).  Pointwise in `t`: Cauchy–Schwarz over the cusps and ABL (`hABL.eis`,
summed over cusps); then Cauchy–Schwarz in `t` (lower Lebesgue integrals) and the weighted
Eisenstein large sieve `eis_combine` on both sides.  The Bessel weight `g` (abstract) is
replaced by an explicit measurable majorant `vmaj` built from its (8.8)/(8.10) bounds.
-/

noncomputable section

open Finset MeasureTheory ComplexConjugate
open scoped ENNReal

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma ablPiece_eq_eisLin {q : ℕ} (Dq : SpectralData q) (c : Dq.CuspIdx) (σ : SL2R) (t : ℝ)
    (a : ℤ) (N : ℝ) (b : ℕ → ℂ) (n'' : ℕ) :
    ablPiece a N b (fun n => Dq.eis c σ n t) n'' =
      eisLin Dq c σ (N / n'') (pieceCoef a b n'') t := by
  unfold ablPiece eisLin dyadicCoprime pieceCoef
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  split_ifs <;> simp

lemma ablPieceTw_eq_eisLin {q : ℕ} (Dq : SpectralData q) (c : Dq.CuspIdx) (σ : SL2R) (t : ℝ)
    (a : ℤ) (N : ℝ) (b : ℕ → ℂ) (u : ℕ → ℂ) (n'' : ℕ) :
    ablPieceTw a N b (fun n => Dq.eis c σ n t) u n'' =
      eisLin Dq c σ (N / n'') (pieceCoefTwS a b u n'') t := by
  rw [ablPieceTw_eq_sumS]
  rfl

/-- Measurable majorant of a weight with (8.8)/(8.10)-type bounds at scale `Z`. -/
def vmaj (Cb Z : ℝ) (t : ℝ) : ℝ :=
  min (Cb * (1 + |Real.log Z|) / (1 + Z))
    (if max (2 * Z) 1 ≤ |t| then Cb * (|t| ^ (-(5 / 2 : ℝ)) + Z / |t| ^ 3)
      else Cb * (1 + |Real.log Z|) / (1 + Z))

lemma measurable_vmaj (Cb Z : ℝ) : Measurable (vmaj Cb Z) := by
  unfold vmaj
  refine Measurable.min measurable_const (Measurable.ite ?_ ?_ measurable_const)
  · exact measurableSet_le measurable_const measurable_id.abs
  · refine (Measurable.add ?_ ?_).const_mul _
    · exact measurable_id.abs.pow_const _
    · exact measurable_const.div (measurable_id.abs.pow_const _)

lemma vmaj_le1 (Cb Z t : ℝ) : vmaj Cb Z t ≤ Cb * (1 + |Real.log Z|) / (1 + Z) :=
  min_le_left _ _

lemma vmaj_le2 {Cb Z t : ℝ} (ht : max (2 * Z) 1 ≤ |t|) :
    vmaj Cb Z t ≤ Cb * (|t| ^ (-(5 / 2 : ℝ)) + Z / |t| ^ 3) := by
  unfold vmaj; rw [if_pos ht]; exact min_le_right _ _

lemma le_vmaj {Cb Z : ℝ} {x t : ℝ} (h1 : x ≤ Cb * (1 + |Real.log Z|) / (1 + Z))
    (h2 : max (2 * Z) 1 ≤ |t| → x ≤ Cb * (|t| ^ (-(5 / 2 : ℝ)) + Z / |t| ^ 3)) :
    x ≤ vmaj Cb Z t := by
  unfold vmaj
  refine le_min h1 ?_
  split_ifs with h
  · exact h2 h
  · exact h1

/-- Superadditivity of the lower integral over a finite sum (no measurability). -/
lemma sum_lintegral_le {ι α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (f : ι → α → ℝ≥0∞) : ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    simp_rw [Finset.sum_insert hi]
    exact (add_le_add_right ih _).trans (le_lintegral_add _ _)

/-- Cauchy–Schwarz for lower integrals of `ofReal √G · ofReal √H`. -/
lemma lint_cs {G H : ℝ → ℝ} (hG : AEMeasurable G) (hH : AEMeasurable H) {X Y : ℝ}
    (hX : ∫⁻ t, ENNReal.ofReal (G t) ≤ ENNReal.ofReal X)
    (hY : ∫⁻ t, ENNReal.ofReal (H t) ≤ ENNReal.ofReal Y) (hX0 : 0 ≤ X) (hY0 : 0 ≤ Y)
    (hG0 : ∀ t, 0 ≤ G t) (hH0 : ∀ t, 0 ≤ H t) :
    ∫⁻ t, ENNReal.ofReal (Real.sqrt (G t)) * ENNReal.ofReal (Real.sqrt (H t)) ≤
      ENNReal.ofReal (Real.sqrt X * Real.sqrt Y) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hf : AEMeasurable (fun t => ENNReal.ofReal (Real.sqrt (G t))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable hG)
  have hg : AEMeasurable (fun t => ENNReal.ofReal (Real.sqrt (H t))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable hH)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hf hg
  have e : ∀ (F : ℝ → ℝ), (∀ t, 0 ≤ F t) →
      (fun t => ENNReal.ofReal (Real.sqrt (F t)) ^ (2 : ℝ)) = fun t => ENNReal.ofReal (F t) := by
    intro F hF; funext t
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num)]
    congr 1
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.sq_sqrt (hF t)]
  rw [e G hG0, e H hH0] at h
  refine h.trans ?_
  have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  calc (∫⁻ t, ENNReal.ofReal (G t)) ^ (1 / 2 : ℝ) * (∫⁻ t, ENNReal.ofReal (H t)) ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal X ^ (1 / 2 : ℝ) * ENNReal.ofReal Y ^ (1 / 2 : ℝ) := by
        gcongr
    _ = ENNReal.ofReal (Real.sqrt X * Real.sqrt Y) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hX0 h12, ENNReal.ofReal_rpow_of_nonneg hY0 h12,
          ← ENNReal.ofReal_mul (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

lemma vmaj_nonneg {Cb Z : ℝ} (hCb : 0 ≤ Cb) (hZ : 0 < Z) (t : ℝ) : 0 ≤ vmaj Cb Z t := by
  unfold vmaj
  refine le_min (by positivity) ?_
  split_ifs
  · have : 0 ≤ |t| ^ (-(5 / 2 : ℝ)) := Real.rpow_nonneg (abs_nonneg t) _
    positivity
  · positivity

/-- Weighted Eisenstein large sieve against `vmaj` (one cusp-pair side). -/
lemma eis_weighted {q : ℕ} (Dq : SpectralData q) (τ : SL2R) {Cb Z Cε μ e M : ℝ}
    (hCb : 0 ≤ Cb) (hZ : 0 < Z) (hCε : 0 ≤ Cε) (hμ : 0 ≤ μ) (hM : 0 ≤ M) (a : ℕ → ℂ)
    (hmeas : ∀ c, AEStronglyMeasurable (fun t : ℝ => ‖eisLin Dq c τ M a t‖ ^ 2))
    (hLS : ∀ K : ℝ, 1 ≤ K →
      (∀ c, IntegrableOn (fun r => ‖eisLin Dq c τ M a r‖ ^ 2) (Set.Icc (-K) K)) ∧
      ∑ c, ∫ r in (-K)..K, ‖eisLin Dq c τ M a r‖ ^ 2 ≤
        Cε * (K ^ 2 + μ * M ^ (1 + e)) * l2sq M a) :
    ∫⁻ t, ENNReal.ofReal (vmaj Cb Z t * ∑ c, ‖eisLin Dq c τ M a t‖ ^ 2) ≤
      ENNReal.ofReal (regBd Cb Z Cε μ e M (l2sq M a)) := by
  have hl2 : 0 ≤ l2sq M a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv0 := vmaj_nonneg hCb hZ
  have e1 : (fun t => ENNReal.ofReal (vmaj Cb Z t * ∑ c, ‖eisLin Dq c τ M a t‖ ^ 2)) =
      fun t => ∑ c, ENNReal.ofReal (‖eisLin Dq c τ M a t‖ ^ 2) * ENNReal.ofReal (vmaj Cb Z t) := by
    funext t
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun c _ => mul_nonneg (hv0 t) (sq_nonneg _))]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  rw [e1, lintegral_finsetSum' _ (f := fun c t =>
      ENNReal.ofReal (‖eisLin Dq c τ M a t‖ ^ 2) * ENNReal.ofReal (vmaj Cb Z t)) (fun c _ =>
    ((hmeas c).aemeasurable.ennreal_ofReal).mul (measurable_vmaj Cb Z).ennreal_ofReal.aemeasurable)]
  have key := eis_combine (fun c r => ENNReal.ofReal (‖eisLin Dq c τ M a r‖ ^ 2)) (vmaj Cb Z)
    (Lc := Cε * l2sq M a) (V := μ * M ^ (1 + e)) hCb hZ (by positivity) (by positivity)
    (vmaj_le1 Cb Z) (fun r hr => vmaj_le2 hr) (fun K hK => by
      obtain ⟨hI, hB⟩ := hLS K hK
      have e2 : ∀ c, ∫⁻ r in Set.Icc (-K) K, ENNReal.ofReal (‖eisLin Dq c τ M a r‖ ^ 2) =
          ENNReal.ofReal (∫ r in (-K)..K, ‖eisLin Dq c τ M a r‖ ^ 2) := by
        intro c
        rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
          ofReal_integral_eq_lintegral_ofReal (hI c)
            (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      simp_rw [e2]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun c _ => intervalIntegral.integral_nonneg
        (by linarith) fun _ _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hB.trans (le_of_eq (by ring))))
  refine key.trans (le_of_eq (congrArg ENNReal.ofReal ?_))
  simp only [regBd]

/-- Pointwise step: Cauchy–Schwarz over cusps, ABL, and `‖g‖ ≤ v`. -/
lemma eis_pointwise {Cu : Type*} [Fintype Cu] (S : Finset ℕ) (cn : ℕ → ℝ)
    {CA gn v : ℝ} (hg0 : 0 ≤ gn) (hgv : gn ≤ v) (x y : Cu → ℝ)
    (P : ℕ → Cu → ℝ) (hx : ∀ c, 0 ≤ x c) (hy : ∀ c, 0 ≤ y c)
    (hABL : Real.sqrt (∑ c, y c ^ 2) ≤ CA * ∑ n ∈ S, cn n * Real.sqrt (∑ c, P n c)) :
    ∑ c, gn * x c * y c ≤
      ∑ n ∈ S, CA * cn n * (Real.sqrt (v * ∑ c, x c ^ 2) * Real.sqrt (v * ∑ c, P n c)) := by
  have hv : 0 ≤ v := hg0.trans hgv
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y
  have hX : 0 ≤ Real.sqrt (∑ c, x c ^ 2) := Real.sqrt_nonneg _
  have e : ∀ n ∈ S, CA * cn n * (Real.sqrt (v * ∑ c, x c ^ 2) * Real.sqrt (v * ∑ c, P n c)) =
      v * Real.sqrt (∑ c, x c ^ 2) * (CA * (cn n * Real.sqrt (∑ c, P n c))) := by
    intro n _
    rw [Real.sqrt_mul hv, Real.sqrt_mul hv]
    have := Real.mul_self_sqrt hv
    calc _ = (Real.sqrt v * Real.sqrt v) * Real.sqrt (∑ c, x c ^ 2) *
          (CA * (cn n * Real.sqrt (∑ c, P n c))) := by ring
      _ = _ := by rw [this]
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, ← Finset.mul_sum]
  calc ∑ c, gn * x c * y c = gn * ∑ c, x c * y c := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    _ ≤ v * (Real.sqrt (∑ c, x c ^ 2) * Real.sqrt (∑ c, y c ^ 2)) :=
        mul_le_mul hgv hcs (Finset.sum_nonneg fun c _ => mul_nonneg (hx c) (hy c)) hv
    _ ≤ v * Real.sqrt (∑ c, x c ^ 2) * (CA * ∑ n ∈ S, cn n * Real.sqrt (∑ c, P n c)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hABL (mul_nonneg hv hX)

/-- `1/2 ≤ N/2/n''` for the smooth divisors `n'' ≤ N`. -/
lemma half_le_of_smooth {a' : ℤ} {N : ℝ} {n'' : ℕ} (hn : n'' ∈ smoothDivisors a' (2 * (N / 2))) :
    1 / 2 ≤ N / 2 / n'' := by
  simp only [smoothDivisors, Finset.mem_filter, Finset.mem_Icc] at hn
  have h1n : (1 : ℝ) ≤ n'' := by exact_mod_cast hn.1.1
  have hnN : (n'' : ℝ) ≤ N := by
    have h2 : (n'' : ℝ) ≤ ⌊2 * (N / 2)⌋₊ := by exact_mod_cast hn.1.2
    have h3 : (⌊2 * (N / 2)⌋₊ : ℝ) ≤ 2 * (N / 2) := Nat.floor_le (by
      by_contra hneg; push Not at hneg
      have : ⌊2 * (N / 2)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      have := hn.1.2; omega)
    linarith
  rw [le_div_iff₀ (by linarith)]; linarith

/-- (d5d) **Eisenstein part of a block** (lower-integral form, summed over cusps). -/
theorem eis_block {q : ℕ} (Dq : SpectralData q) (σ : SL2R) (g : ℝ → ℂ)
    {Cb Z Cε μ e : ℝ} (hCb : 0 ≤ Cb) (hZ : 0 < Z) (hCε : 0 ≤ Cε) (hμ : 0 ≤ μ)
    (h1 : ∀ t : ℝ, ‖g t‖ ≤ Cb * (1 + |Real.log Z|) / (1 + Z))
    (h2 : ∀ t : ℝ, max (2 * Z) 1 ≤ |t| → ‖g t‖ ≤ Cb * (|t| ^ (-(5 / 2 : ℝ)) + Z / |t| ^ 3))
    (hmeas : ∀ τ : SL2R, (τ = 1 ∨ τ = σ) → ∀ M' : ℝ, ∀ a : ℕ → ℂ, ∀ c,
      AEStronglyMeasurable (fun t : ℝ => ‖eisLin Dq c τ M' a t‖ ^ 2))
    (hLS : ∀ τ : SL2R, (τ = 1 ∨ τ = σ) → ∀ K : ℝ, 1 ≤ K → ∀ M' : ℝ, 1 / 2 ≤ M' →
      ∀ a : ℕ → ℂ,
      (∀ c, IntegrableOn (fun r => ‖eisLin Dq c τ M' a r‖ ^ 2) (Set.Icc (-K) K)) ∧
      ∑ c, ∫ r in (-K)..K, ‖eisLin Dq c τ M' a r‖ ^ 2 ≤
        Cε * (K ^ 2 + μ * M' ^ (1 + e)) * l2sq M' a)
    (a' : ℤ) (M N : ℝ) (hM : 1 / 2 ≤ M) (A B : ℕ → ℂ) {CA : ℝ} (hCA : 0 ≤ CA)
    (u : ℕ → ℕ → ℂ) (hu : TwistBounded u)
    (hABL : ∀ t : ℝ,
      Real.sqrt (∑ c, ‖ablLeft a' (N / 2) B (fun n => Dq.eis c σ n t)‖ ^ 2) ≤
        CA * ∑ n'' ∈ smoothDivisors a' (2 * (N / 2)), (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
          Real.sqrt (∑ c, ‖ablPieceTw a' (N / 2) B (fun n => Dq.eis c σ n t) (u n'') n''‖ ^ 2)) :
    ∫⁻ t, ENNReal.ofReal (∑ c, ‖g t‖ *
        ‖conj (eisLin Dq c 1 M (fun m => conj (A m)) t)‖ *
        ‖ablLeft a' (N / 2) B (fun n => Dq.eis c σ n t)‖) ≤
      ENNReal.ofReal (CA * ∑ n'' ∈ smoothDivisors a' (2 * (N / 2)),
        (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
        (Real.sqrt (regBd Cb Z Cε μ e M (l2sq M (fun m => conj (A m)))) *
          Real.sqrt (regBd Cb Z Cε μ e (N / 2 / n'')
            (l2sq (N / 2 / n'') (pieceCoef a' B n''))))) := by
  set S := smoothDivisors a' (2 * (N / 2))
  set cn : ℕ → ℝ := fun n'' => (|(a' : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2)
  have hcn : ∀ n, 0 ≤ cn n := fun n => by positivity
  set v := vmaj Cb Z
  have hv0 := vmaj_nonneg hCb hZ
  set G : ℝ → ℝ := fun t => v t * ∑ c, ‖eisLin Dq c 1 M (fun m => conj (A m)) t‖ ^ 2
  set H : ℕ → ℝ → ℝ := fun n'' t =>
    v t * ∑ c, ‖eisLin Dq c σ (N / 2 / n'') (pieceCoefTwS a' B (u n'') n'') t‖ ^ 2
  have hG0 : ∀ t, 0 ≤ G t := fun t =>
    mul_nonneg (hv0 t) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hH0 : ∀ n t, 0 ≤ H n t := fun n t =>
    mul_nonneg (hv0 t) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hGm : AEMeasurable G := (measurable_vmaj Cb Z).aemeasurable.mul
    (Finset.aemeasurable_fun_sum _ fun c _ => (hmeas 1 (Or.inl rfl) M _ c).aemeasurable)
  have hHm : ∀ n, AEMeasurable (H n) := fun n => (measurable_vmaj Cb Z).aemeasurable.mul
    (Finset.aemeasurable_fun_sum _ fun c _ => (hmeas σ (Or.inr rfl) _ _ c).aemeasurable)
  -- pointwise bound
  have hpt : ∀ t, ∑ c, ‖g t‖ * ‖conj (eisLin Dq c 1 M (fun m => conj (A m)) t)‖ *
        ‖ablLeft a' (N / 2) B (fun n => Dq.eis c σ n t)‖ ≤
      ∑ n'' ∈ S, CA * cn n'' * (Real.sqrt (G t) * Real.sqrt (H n'' t)) := by
    intro t
    have := eis_pointwise S cn (norm_nonneg (g t))
      (le_vmaj (h1 t) (h2 t)) (fun c => ‖conj (eisLin Dq c 1 M (fun m => conj (A m)) t)‖)
      (fun c => ‖ablLeft a' (N / 2) B (fun n => Dq.eis c σ n t)‖)
      (fun n'' c => ‖eisLin Dq c σ (N / 2 / n'') (pieceCoefTwS a' B (u n'') n'') t‖ ^ 2)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (by
        refine (hABL t).trans (le_of_eq ?_)
        congr 1
        refine Finset.sum_congr rfl fun n'' _ => ?_
        simp_rw [ablPieceTw_eq_eisLin]; rfl)
    simpa only [G, H, RCLike.norm_conj] using this
  have hl2 : ∀ M' c, 0 ≤ l2sq M' c := fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX := eis_weighted Dq 1 hCb hZ hCε hμ (by linarith : (0 : ℝ) ≤ M) (fun m => conj (A m))
    (hmeas 1 (Or.inl rfl) M _) (fun K hK => hLS 1 (Or.inl rfl) K hK M hM _)
  have hY : ∀ n'' ∈ S, ∫⁻ t, ENNReal.ofReal (H n'' t) ≤
      ENNReal.ofReal (regBd Cb Z Cε μ e (N / 2 / n'') (l2sq (N / 2 / n'') (pieceCoef a' B n''))) :=
    fun n'' hn => (eis_weighted Dq σ hCb hZ hCε hμ (by linarith [half_le_of_smooth hn])
      (pieceCoefTwS a' B (u n'') n'') (hmeas σ (Or.inr rfl) _ _)
      (fun K hK => hLS σ (Or.inr rfl) K hK _ (half_le_of_smooth hn) _)).trans
      (ENNReal.ofReal_le_ofReal (regBd_mono hCb hZ hCε hμ
        (by linarith [half_le_of_smooth hn])
        (l2sq_pieceCoefTwS_le (N / 2 / n'') a' B (hu n'') n'')))
  have hrb : ∀ M' ℓ, 0 ≤ ℓ → 0 ≤ M' → 0 ≤ regBd Cb Z Cε μ e M' ℓ := by
    intro M' ℓ hℓ hM'; unfold regBd; positivity
  have hsG : AEMeasurable fun t => ENNReal.ofReal (Real.sqrt (G t)) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (Real.continuous_sqrt.measurable.comp_aemeasurable hGm)
  have hsH : ∀ n, AEMeasurable fun t => ENNReal.ofReal (Real.sqrt (H n t)) := fun n =>
    ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.continuous_sqrt.measurable.comp_aemeasurable (hHm n))
  calc ∫⁻ t, ENNReal.ofReal (∑ c, ‖g t‖ *
        ‖conj (eisLin Dq c 1 M (fun m => conj (A m)) t)‖ *
        ‖ablLeft a' (N / 2) B (fun n => Dq.eis c σ n t)‖)
      ≤ ∫⁻ t, ∑ n'' ∈ S, ENNReal.ofReal (CA * cn n'') *
          (ENNReal.ofReal (Real.sqrt (G t)) * ENNReal.ofReal (Real.sqrt (H n'' t))) := by
        refine lintegral_mono fun t => ?_
        refine (ENNReal.ofReal_le_ofReal (hpt t)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => by
          have := hcn n; positivity)]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [ENNReal.ofReal_mul (by have := hcn n; positivity),
          ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ = ∑ n'' ∈ S, ENNReal.ofReal (CA * cn n'') *
          ∫⁻ t, ENNReal.ofReal (Real.sqrt (G t)) * ENNReal.ofReal (Real.sqrt (H n'' t)) := by
        rw [lintegral_finsetSum' _ (f := fun n t => ENNReal.ofReal (CA * cn n) *
          (ENNReal.ofReal (Real.sqrt (G t)) * ENNReal.ofReal (Real.sqrt (H n t))))
          fun n _ => (hsG.mul (hsH n)).const_mul _]
        refine Finset.sum_congr rfl fun n _ => ?_
        exact lintegral_const_mul'' _ (hsG.mul (hsH n))
    _ ≤ ∑ n'' ∈ S, ENNReal.ofReal (CA * cn n'') *
          ENNReal.ofReal (Real.sqrt (regBd Cb Z Cε μ e M (l2sq M (fun m => conj (A m)))) *
            Real.sqrt (regBd Cb Z Cε μ e (N / 2 / n'')
              (l2sq (N / 2 / n'') (pieceCoef a' B n'')))) := by
        refine Finset.sum_le_sum fun n hn => mul_le_mul_right ?_ _
        have h12 := half_le_of_smooth hn
        exact lint_cs hGm (hHm n) hX (hY n hn) (hrb _ _ (hl2 _ _) (by linarith))
          (hrb _ _ (hl2 _ _) (by linarith)) hG0 (hH0 n)
    _ = _ := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun n _ =>
          mul_nonneg hCA (mul_nonneg (hcn n) (by positivity)))]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg hCA (hcn n)), mul_assoc]

end Thm102S

end Goldbach1745928.V7.Spectral
