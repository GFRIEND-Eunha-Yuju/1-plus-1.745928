import Goldbach1745928.V7.Spectral.ExceptionalPieces

/-!
# Exceptional spectrum, fixed level: the two cases of Lichtman's proof of Thm 9.1
(owner: spec2)
-/

noncomputable section

open Complex Finset ComplexConjugate MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.V7.Spectral

lemma exc_facts {q : ℕ} (D : SpectralData q) (hKS : ∀ j, (D.κ j).im ≤ 7 / 64)
    (j : D.MaassIdx) (hj : D.IsExceptional j) :
    D.κ j = ((D.κ j).im : ℂ) * I ∧ 0 < (D.κ j).im ∧ (D.κ j).im ≤ 7 / 64 ∧
      ‖D.κ j‖ = (D.κ j).im ∧
      Complex.cosh (Real.pi * D.κ j) = ((Real.cos (Real.pi * (D.κ j).im) : ℝ) : ℂ) ∧
      0 < Real.cos (Real.pi * (D.κ j).im) ∧ Real.cos (Real.pi * (D.κ j).im) ≤ 1 := by
  unfold SpectralData.IsExceptional at hj
  have hre : (D.κ j).re = 0 := by
    rcases D.κ_spec j with ⟨h0, _⟩ | ⟨h, _, _⟩
    · rw [h0] at hj; exact absurd hj (lt_irrefl 0)
    · exact h
  set t := (D.κ j).im
  have e : D.κ j = (t : ℂ) * I := Complex.ext (by simp [hre]) (by simp [t])
  have ht := hKS j
  refine ⟨e, hj, ht, ?_, ?_, ?_, Real.cos_le_one _⟩
  · rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hj]
  · rw [e, ← mul_assoc, show ((Real.pi : ℂ) * t) = ((Real.pi * t : ℝ) : ℂ) by push_cast; ring,
      Complex.cosh_mul_I, Complex.ofReal_cos]
  · apply Real.cos_pos_of_mem_Ioo
    constructor
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]

/-- `(XY)^{2t} ≤ 1 + (XY)^{7/32}` for `0 < 2t ≤ 7/32`. -/
lemma rpow_le_one_add {Z t : ℝ} (hZ : 0 ≤ Z) (ht0 : 0 ≤ t) (ht : 2 * t ≤ 7 / 32) :
    Z ^ (2 * t) ≤ 1 + Z ^ (7 / 32 : ℝ) := by
  by_cases h : Z ≤ 1
  · have := Real.rpow_le_one hZ h (by linarith : (0 : ℝ) ≤ 2 * t)
    have := Real.rpow_nonneg hZ (7 / 32 : ℝ)
    linarith
  · push Not at h
    have := Real.rpow_le_rpow_of_exponent_le h.le ht
    linarith

/-- Case `μN` not small: the large sieve with `K = 1` suffices. -/
theorem exc_caseA {q : ℕ} (D : SpectralData q) (hKS : ∀ j, (D.κ j).im ≤ 7 / 64)
    (σ : SL2R) {μ N X ε CM Y1 : ℝ} (hμ : 0 < μ) (hN : 1 ≤ N) (hX : 1 ≤ X)
    (a : ℕ → ℂ) (F : Finset D.MaassIdx) (hCM : 0 ≤ CM) (hY1 : 0 < Y1) (hY1' : Y1 ≤ 1)
    (hLS : ∑ j ∈ F.filter (fun j => ‖D.κ j‖ ≤ 1),
        ‖∑ n ∈ dyadic N, a n * D.ρ j σ n‖ ^ 2 / ‖Complex.cosh (Real.pi * D.κ j)‖ ≤
      CM * (1 ^ 2 + μ * N ^ (1 + ε * (1 - 7 / 32))) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2)
    (hbig : Y1 < 8 * Real.pi * μ * N) :
    ∑ j ∈ F.filter (fun j => D.IsExceptional j),
        X ^ (2 * (D.κ j).im) * ‖∑ n ∈ dyadic N, a n * D.ρ j σ n‖ ^ 2 ≤
      CM * (8 * Real.pi / Y1 + 1) * (1 + (μ * N * X) ^ (7 / 32 : ℝ)) *
        (1 + (μ * N ^ (1 + ε)) ^ (1 - 7 / 32 : ℝ)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2 := by
  set l2 := ∑ n ∈ dyadic N, ‖a n‖ ^ 2
  have hl2 : 0 ≤ l2 := by positivity
  have hX0 : 0 < X := by linarith
  have hN0 : 0 < N := by linarith
  set θ : ℝ := 7 / 32
  have step1 : ∑ j ∈ F.filter (fun j => D.IsExceptional j),
      X ^ (2 * (D.κ j).im) * ‖∑ n ∈ dyadic N, a n * D.ρ j σ n‖ ^ 2 ≤
      X ^ θ * ∑ j ∈ F.filter (fun j => ‖D.κ j‖ ≤ 1),
        ‖∑ n ∈ dyadic N, a n * D.ρ j σ n‖ ^ 2 / ‖Complex.cosh (Real.pi * D.κ j)‖ := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun j hj => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => by positivity)
    · show _ ≤ X ^ θ * (‖∑ n ∈ dyadic N, a n * D.ρ j σ n‖ ^ 2 /
        ‖Complex.cosh (Real.pi * D.κ j)‖)
      obtain ⟨_, ht0, ht, _, hcosh, hc0, hc1⟩ := exc_facts D hKS j (Finset.mem_filter.mp hj).2
      rw [hcosh, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
      have hXt : X ^ (2 * (D.κ j).im) ≤ X ^ θ :=
        Real.rpow_le_rpow_of_exponent_le hX (by simp only [θ]; linarith)
      have hdiv : ‖∑ n ∈ dyadic N, a n * D.ρ j σ n‖ ^ 2 ≤
          ‖∑ n ∈ dyadic N, a n * D.ρ j σ n‖ ^ 2 / Real.cos (Real.pi * (D.κ j).im) :=
        le_div_self (by positivity) hc0 hc1
      exact mul_le_mul hXt hdiv (by positivity) (by positivity)
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      obtain ⟨_, _, ht, hn, _⟩ := exc_facts D hKS j hj.2
      exact ⟨hj.1, by rw [hn]; linarith⟩
  refine step1.trans ?_
  refine (mul_le_mul_of_nonneg_left hLS (by positivity)).trans ?_
  -- `X^θ (1 + μ N^{1+ε'}) ≤ (8π/Y1 + 1)(1 + (μNX)^θ)(1 + (μN^{1+ε})^{1-θ})`
  have hsplit := rpow_split (θ := θ) (ε := ε) hμ hN0 hX0
  have hmN : Y1 / (8 * Real.pi) < μ * N := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hXθ : X ^ θ ≤ (8 * Real.pi / Y1) * (μ * N * X) ^ θ := by
    have hmN0 : 0 < μ * N := by positivity
    have hmN1 : (Y1 / (8 * Real.pi)) ^ θ ≤ (μ * N) ^ θ :=
      Real.rpow_le_rpow (by positivity) hmN.le (by simp only [θ]; norm_num)
    have hy : Y1 / (8 * Real.pi) ≤ (Y1 / (8 * Real.pi)) ^ θ := by
      apply Real.self_le_rpow_of_le_one (by positivity) _ (by simp only [θ]; norm_num)
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    rw [Real.mul_rpow hmN0.le hX0.le]
    have : X ^ θ * (Y1 / (8 * Real.pi)) ≤ (μ * N) ^ θ * X ^ θ := by
      nlinarith [Real.rpow_nonneg hX0.le θ]
    rw [div_mul_eq_mul_div, le_div_iff₀ hY1]
    have h8 : 0 < 8 * Real.pi := by positivity
    have := mul_le_mul_of_nonneg_right this h8.le
    have e : X ^ θ * (Y1 / (8 * Real.pi)) * (8 * Real.pi) = X ^ θ * Y1 := by
      field_simp
    rw [e] at this
    linarith
  have hA : 0 ≤ (μ * N * X) ^ θ := by positivity
  have hB : 0 ≤ (μ * N ^ (1 + ε)) ^ (1 - θ) := by positivity
  have hfin : X ^ θ * (1 ^ 2 + μ * N ^ (1 + ε * (1 - θ))) ≤
      (8 * Real.pi / Y1 + 1) * (1 + (μ * N * X) ^ θ) * (1 + (μ * N ^ (1 + ε)) ^ (1 - θ)) := by
    rw [one_pow, mul_add, mul_one, hsplit]
    have h8 : 0 ≤ 8 * Real.pi / Y1 := by positivity
    generalize 8 * Real.pi / Y1 = c8 at h8 hXθ ⊢
    generalize (μ * N * X) ^ θ = A at hA hXθ ⊢
    generalize (μ * N ^ (1 + ε)) ^ (1 - θ) = B at hB ⊢
    nlinarith [mul_nonneg h8 hA, mul_nonneg (mul_nonneg h8 hA) hB, mul_nonneg hA hB,
      mul_nonneg h8 hB]
  calc X ^ θ * (CM * (1 ^ 2 + μ * N ^ (1 + ε * (1 - θ))) * l2)
      = CM * (X ^ θ * (1 ^ 2 + μ * N ^ (1 + ε * (1 - θ)))) * l2 := by ring
    _ ≤ CM * ((8 * Real.pi / Y1 + 1) * (1 + (μ * N * X) ^ θ) *
          (1 + (μ * N ^ (1 + ε)) ^ (1 - θ))) * l2 := by gcongr
    _ = _ := by ring

/-- Case `μN` small: Kuznetsov with empty Kloosterman side. -/
theorem exc_caseB {q : ℕ} (D : SpectralData q) (hKS : ∀ j, (D.κ j).im ≤ 7 / 64)
    (T : BesselTransforms) (σ : SL2R) {N X Y c sgn A0 A CM CH CE V : ℝ}
    (a : ℕ → ℂ) (F : Finset D.MaassIdx) (φ : ℝ → ℂ)
    (hY : 0 < Y) (hX : 1 ≤ X) (hc : 0 < c) (hsgn : sgn = 1 ∨ sgn = -1)
    (hA0 : 0 ≤ A0) (hA : 0 ≤ A) (hCM : 0 ≤ CM) (hCH : 0 ≤ CH) (hCE : 0 ≤ CE) (hV : 0 ≤ V)
    (hlow : ∀ t : ℝ, 0 < t → t ≤ 1 / 4 →
      (T.hat φ (t * I)).im = 0 ∧ c * Y ^ (-2 * t) ≤ sgn * (T.hat φ (t * I)).re)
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
    (hkuz : Summable (holoB D T σ N a φ) ∧ Summable (maassB D T σ N a φ) ∧
      (∀ c, Integrable (eisB D T σ N a φ c)) ∧
      (1 / (2 * Real.pi) : ℂ) * ∑' p, holoB D T σ N a φ p
        + ∑' j, maassB D T σ N a φ j
        + (1 / Real.pi : ℂ) * ∑ c, ∫ r, eisB D T σ N a φ c r = 0) :
    ∑ j ∈ F.filter (fun j => D.IsExceptional j),
        X ^ (2 * (D.κ j).im) * ‖∑ n ∈ dyadic N, a n * D.ρ j σ n‖ ^ 2 ≤
      (1 + (X * Y) ^ (7 / 32 : ℝ)) / c *
        ((A0 + 17 * A) * (CM + 4 * CH + CE) * (1 + V) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2) := by
  set l2 := ∑ n ∈ dyadic N, ‖a n‖ ^ 2
  have hl2 : 0 ≤ l2 := by positivity
  obtain ⟨sH, sM, iE, hid⟩ := hkuz
  set Z := 1 + (X * Y) ^ (7 / 32 : ℝ)
  have hZ : 0 ≤ Z := by positivity
  -- exceptional terms
  have hexc : ∀ j, D.IsExceptional j →
      0 ≤ sgn * (maassB D T σ N a φ j).re ∧
      X ^ (2 * (D.κ j).im) * ‖∑ n ∈ dyadic N, a n * D.ρ j σ n‖ ^ 2 ≤
        Z / c * (sgn * (maassB D T σ N a φ j).re) := by
    intro j hj
    obtain ⟨e, ht0, ht, _, hcosh, hc0, hc1⟩ := exc_facts D hKS j hj
    set t := (D.κ j).im
    obtain ⟨him, hlo⟩ := hlow t ht0 (by linarith)
    set L2 := ‖linF N a (fun n => D.ρ j σ n)‖ ^ 2
    have hL2 : 0 ≤ L2 := by positivity
    have hre : sgn * (maassB D T σ N a φ j).re =
        L2 * (sgn * (T.hat φ (t * I)).re) / Real.cos (Real.pi * t) := by
      simp only [maassB]
      rw [hcosh, e]
      have hh : T.hat φ (t * I) = (((T.hat φ (t * I)).re : ℝ) : ℂ) :=
        Complex.ext (by simp) (by simp [him])
      rw [hh, ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
      simp only [Complex.ofReal_re, L2]
      ring
    have hYt : 0 < Y ^ (-2 * t) := Real.rpow_pos_of_pos hY _
    have hpos : L2 * (c * Y ^ (-2 * t)) ≤ sgn * (maassB D T σ N a φ j).re := by
      rw [hre, le_div_iff₀ hc0]
      calc L2 * (c * Y ^ (-2 * t)) * Real.cos (Real.pi * t) ≤ L2 * (c * Y ^ (-2 * t)) := by
            have : 0 ≤ L2 * (c * Y ^ (-2 * t)) := by positivity
            nlinarith
        _ ≤ L2 * (sgn * (T.hat φ (t * I)).re) := mul_le_mul_of_nonneg_left hlo hL2
    refine ⟨le_trans (by positivity) hpos, ?_⟩
    have hXY : X ^ (2 * t) = (X * Y) ^ (2 * t) * Y ^ (-2 * t) := by
      rw [Real.mul_rpow (by linarith) hY.le, mul_assoc, ← Real.rpow_add hY]; simp
    have hZt : (X * Y) ^ (2 * t) ≤ Z :=
      rpow_le_one_add (by positivity) ht0.le (by linarith)
    show X ^ (2 * t) * L2 ≤ _
    rw [hXY, div_mul_eq_mul_div, le_div_iff₀ hc]
    calc (X * Y) ^ (2 * t) * Y ^ (-2 * t) * L2 * c
        = (X * Y) ^ (2 * t) * (L2 * (c * Y ^ (-2 * t))) := by ring
      _ ≤ Z * (sgn * (maassB D T σ N a φ j).re) :=
          mul_le_mul hZt hpos (by positivity) hZ
  -- the regular, holomorphic and Eisenstein bounds
  have hreg := maass_reg_bound D T σ N a φ hA0 hA (by positivity) hV h1 h2 hMLS
  have hhol := holo_bound D T σ N a φ hA (by positivity) hV h3 hHLS
  have heis := eis_bound D T σ N a φ hA0 hA (by positivity) hV h1 h2 iE hELS
  have hposp := sum_pos_part_le sM (fun j => D.IsExceptional j) hsgn
    (fun j hj => (hexc j hj).1) hreg F
  have hM : ‖∑' j, maassB D T σ N a φ j‖ ≤
      (A + 16 * A) * (4 * (CH * l2)) * (1 + V) + (A0 + 16 * A) * (CE * l2) * (1 + V) := by
    have e : ∑' j, maassB D T σ N a φ j = -((1 / (2 * Real.pi) : ℂ) * ∑' p, holoB D T σ N a φ p
        + (1 / Real.pi : ℂ) * ∑ c, ∫ r, eisB D T σ N a φ c r) := by
      linear_combination hid
    rw [e, norm_neg]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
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
  have hsgnM := (le_abs_self _).trans (abs_sgn_re_le hsgn (∑' j, maassB D T σ N a φ j))
  calc ∑ j ∈ F.filter (fun j => D.IsExceptional j),
        X ^ (2 * (D.κ j).im) * ‖∑ n ∈ dyadic N, a n * D.ρ j σ n‖ ^ 2
      ≤ ∑ j ∈ F.filter (fun j => D.IsExceptional j),
          Z / c * (sgn * (maassB D T σ N a φ j).re) :=
        Finset.sum_le_sum fun j hj => (hexc j (Finset.mem_filter.mp hj).2).2
    _ = Z / c * ∑ j ∈ F.filter (fun j => D.IsExceptional j),
          sgn * (maassB D T σ N a φ j).re := by rw [Finset.mul_sum]
    _ ≤ Z / c * ((A + 16 * A) * (4 * (CH * l2)) * (1 + V) +
          (A0 + 16 * A) * (CE * l2) * (1 + V) + (A0 + 16 * A) * (CM * l2) * (1 + V)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h1V : 0 ≤ (1 + V) * l2 := by positivity
        have : (A + 16 * A) * (4 * (CH * l2)) * (1 + V) + (A0 + 16 * A) * (CE * l2) * (1 + V) +
            (A0 + 16 * A) * (CM * l2) * (1 + V) =
            ((A + 16 * A) * (4 * CH) + (A0 + 16 * A) * CE + (A0 + 16 * A) * CM) *
              ((1 + V) * l2) := by ring
        rw [this, show (A0 + 17 * A) * (CM + 4 * CH + CE) * (1 + V) * l2 =
          ((A0 + 17 * A) * (CM + 4 * CH + CE)) * ((1 + V) * l2) by ring]
        apply mul_le_mul_of_nonneg_right _ h1V
        nlinarith [mul_nonneg hA0 hCH, mul_nonneg hA hCE, mul_nonneg hA hCM]

end Goldbach1745928.V7.Spectral
