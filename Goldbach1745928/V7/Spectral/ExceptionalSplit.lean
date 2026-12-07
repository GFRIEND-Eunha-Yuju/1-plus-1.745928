import Goldbach1745928.V7.Spectral.ExceptionalCases

/-!
# Kuznetsov with a nonzero Kloosterman side: lower and upper bounds (owner: spec2)

From the bilinear Kuznetsov identity `holo + maass + eis = G`, Bessel bounds and the large
sieve for the regular parts:
* `spec_lower`: `∑_{exc} sgn Re(maassB_j) ≤ ‖G‖ + R`,
* `spec_upper`: `‖G‖ ≤ E + R` if the exceptional terms satisfy `∑_{exc} ‖maassB_j‖ ≤ E`,
with `R = (A₀ + 17A)(C_M + 4C_H + C_E)(1+V)‖a‖²`.
-/

noncomputable section

open Complex Finset ComplexConjugate MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.V7.Spectral

section
variable {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R) {N A0 A CM CH CE V : ℝ}
  (a : ℕ → ℂ) (φ : ℝ → ℂ) (G : ℂ)

/-- The regular, holomorphic and Eisenstein contributions. -/
lemma spec_rest (hA0 : 0 ≤ A0) (hA : 0 ≤ A) (hCM : 0 ≤ CM) (hCH : 0 ≤ CH) (hCE : 0 ≤ CE)
    (hV : 0 ≤ V)
    (h1 : ∀ r : ℝ, ‖T.hat φ r‖ ≤ A0)
    (h2 : ∀ r : ℝ, 1 ≤ |r| → ‖T.hat φ r‖ ≤ A / (|r| ^ 2 * Real.sqrt |r|))
    (h3 : ∀ ℓ : ℕ, 1 ≤ ℓ → ‖T.tilde φ ℓ‖ ≤ A / ((ℓ : ℝ) ^ 2 * Real.sqrt ℓ))
    (hMLS : ∀ K : ℝ, 1 ≤ K → ∀ F : Finset D.MaassIdx,
      ∑ j ∈ F.filter (fun j => ‖D.κ j‖ ≤ K),
        ‖linF N a (fun n => D.ρ j σ n)‖ ^ 2 / ‖Complex.cosh (Real.pi * D.κ j)‖ ≤
          (CM * ∑ n ∈ dyadic N, ‖a n‖ ^ 2) * (K ^ 2 * (1 + V)))
    (hHLS : ∀ K : ℝ, 1 ≤ K → ∀ G : Finset (Σ k : ℕ, Fin (D.holoDim k)),
      ∑ p ∈ G.filter (fun p => Even p.1 ∧ 2 ≤ p.1 ∧ (p.1 : ℝ) ≤ K),
        ((p.1 - 1).factorial : ℝ) / (4 * Real.pi) ^ (p.1 - 1) *
          ‖linF N a (holoCoef D σ p)‖ ^ 2 ≤ (CH * ∑ n ∈ dyadic N, ‖a n‖ ^ 2) * (K ^ 2 * (1 + V)))
    (hELS : ∀ K : ℝ, 1 ≤ K →
      ∑ c, ∫⁻ r in Set.Icc (-K) K, ENNReal.ofReal (‖linF N a (fun n => D.eis c σ n r)‖ ^ 2) ≤
        ENNReal.ofReal ((CE * ∑ n ∈ dyadic N, ‖a n‖ ^ 2) * (K ^ 2 * (1 + V))))
    (sH : Summable (holoB D T σ N a φ)) (iE : ∀ c, Integrable (eisB D T σ N a φ c)) :
    (∀ F : Finset D.MaassIdx, ∑ j ∈ F.filter (fun j => ¬ D.IsExceptional j),
        ‖maassB D T σ N a φ j‖ ≤ (A0 + 16 * A) * (CM * ∑ n ∈ dyadic N, ‖a n‖ ^ 2) * (1 + V)) ∧
    ‖(1 / (2 * Real.pi) : ℂ) * ∑' p, holoB D T σ N a φ p
        + (1 / Real.pi : ℂ) * ∑ c, ∫ r, eisB D T σ N a φ c r‖ ≤
      (A + 16 * A) * (4 * (CH * ∑ n ∈ dyadic N, ‖a n‖ ^ 2)) * (1 + V) +
        (A0 + 16 * A) * (CE * ∑ n ∈ dyadic N, ‖a n‖ ^ 2) * (1 + V) := by
  set l2 := ∑ n ∈ dyadic N, ‖a n‖ ^ 2
  have hl2 : 0 ≤ l2 := by positivity
  have hreg := maass_reg_bound D T σ N a φ hA0 hA (by positivity) hV h1 h2 hMLS
  have hhol := holo_bound D T σ N a φ hA (by positivity) hV h3 hHLS
  have heis := eis_bound D T σ N a φ hA0 hA (by positivity) hV h1 h2 iE hELS
  refine ⟨hreg, (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · rw [norm_mul]
    have hn : ‖(1 / (2 * Real.pi) : ℂ)‖ ≤ 1 := by
      rw [show (1 / (2 * Real.pi) : ℂ) = ((1 / (2 * Real.pi) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    have := norm_tsum_le_of_finset sH hhol
    calc _ ≤ 1 * ‖∑' p, holoB D T σ N a φ p‖ :=
          mul_le_mul_of_nonneg_right hn (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact this
  · rw [norm_mul]
    have hn : ‖(1 / Real.pi : ℂ)‖ ≤ 1 := by
      rw [show (1 / Real.pi : ℂ) = ((1 / Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    have := (norm_sum_le _ _).trans heis
    calc _ ≤ 1 * ‖∑ c, ∫ r, eisB D T σ N a φ c r‖ :=
          mul_le_mul_of_nonneg_right hn (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact this

end

/-- Lower bound for the exceptional part from the identity `holo + maass + eis = G`. -/
lemma spec_lower {ι : Type*} {f : ι → ℂ} (hf : Summable f) (P : ι → Prop) [DecidablePred P]
    {sgn : ℝ} (hs : sgn = 1 ∨ sgn = -1) (hP : ∀ j, P j → 0 ≤ sgn * (f j).re)
    {Rm Rr : ℝ} (hreg : ∀ F : Finset ι, ∑ j ∈ F.filter (fun j => ¬ P j), ‖f j‖ ≤ Rm)
    {H G : ℂ} (hH : ‖H‖ ≤ Rr) (hid : H + ∑' j, f j = G) (F : Finset ι) :
    ∑ j ∈ F.filter P, sgn * (f j).re ≤ ‖G‖ + Rr + Rm := by
  have h1 := sum_pos_part_le hf P hs hP hreg F
  have h2 := (le_abs_self _).trans (abs_sgn_re_le hs (∑' j, f j))
  have e : ∑' j, f j = G - H := by rw [← hid]; ring
  have h3 : ‖∑' j, f j‖ ≤ ‖G‖ + Rr := by
    rw [e]; exact (norm_sub_le _ _).trans (by linarith)
  linarith

/-- Real-part version of `spec_lower`: `∑_{exc} sgn Re f_j ≤ sgn Re G + R`. -/
lemma spec_lower_re {ι : Type*} {f : ι → ℂ} (hf : Summable f) (P : ι → Prop) [DecidablePred P]
    {sgn : ℝ} (hs : sgn = 1 ∨ sgn = -1) (hP : ∀ j, P j → 0 ≤ sgn * (f j).re)
    {Rm Rr : ℝ} (hreg : ∀ F : Finset ι, ∑ j ∈ F.filter (fun j => ¬ P j), ‖f j‖ ≤ Rm)
    {H G : ℂ} (hH : ‖H‖ ≤ Rr) (hid : H + ∑' j, f j = G) (F : Finset ι) :
    ∑ j ∈ F.filter P, sgn * (f j).re ≤ sgn * G.re + Rr + Rm := by
  have h1 := sum_pos_part_le hf P hs hP hreg F
  have e : ∑' j, f j = G - H := by rw [← hid]; ring
  have h2 : sgn * (∑' j, f j).re ≤ sgn * G.re + Rr := by
    rw [e, Complex.sub_re, mul_sub]
    have h3 := abs_sgn_re_le hs H
    have h4 := neg_abs_le (sgn * H.re)
    linarith
  linarith

/-- Upper bound for the Kloosterman side `G` from bounds for every spectral part. -/
lemma spec_upper {ι : Type*} {f : ι → ℂ} (hf : Summable f) (P : ι → Prop) [DecidablePred P]
    {E Rm Rr : ℝ} (hE : ∀ F : Finset ι, ∑ j ∈ F.filter P, ‖f j‖ ≤ E)
    (hreg : ∀ F : Finset ι, ∑ j ∈ F.filter (fun j => ¬ P j), ‖f j‖ ≤ Rm)
    {H G : ℂ} (hH : ‖H‖ ≤ Rr) (hid : H + ∑' j, f j = G) :
    ‖G‖ ≤ E + Rr + Rm := by
  have h : ‖∑' j, f j‖ ≤ E + Rm := norm_tsum_le_of_finset hf fun F => by
    rw [← Finset.sum_filter_add_sum_filter_not F P]
    exact add_le_add (hE F) (hreg F)
  rw [← hid]
  exact (norm_add_le _ _).trans (by linarith)

end Goldbach1745928.V7.Spectral
