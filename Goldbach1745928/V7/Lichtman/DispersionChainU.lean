import Goldbach1745928.V7.Lichtman.DispersionUnif
import Goldbach1745928.V7.Lichtman.DispersionChain

/-!
# Dispersion chain with the gap exponent `Cl` chosen per `x`

`Prop45U` is `Prop45` with `∃ Cl` moved after `∀ x` (so the gap `N/(log x)^Cl` may be
`N x^{-η}`); `coreBound_of_partsU : Prop45U → Lemma47 → E3BoundU → CoreBound` is a copy of
`coreBound_of_parts` using the `Cl`-uniform `E3BoundU`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- Lichtman Prop 4.5 with the gap exponent depending on `x`. -/
def Prop45U : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ c₀ : ℝ, 1 ≤ c₀ →
  ∀ (B : ℕ) (K : ℝ → ℝ),
  ∀ A : ℝ, 0 < A →
  ∃ C K' X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∃ Cl : ℝ,
  ∀ (N M Q E F S R : ℝ) (a : ℤ), CoreScales ε c₀ x N M Q E F S R a →
  ∀ (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ), CoreCoeffs x a α β γ c c' →
    SiegelWalfiszAt (fun n => (α n : ℂ)) N B K →
    ‖coreSum α β γ c c' N M Q E F S R a‖ ≤
      C * x / Real.log x ^ A +
        K' * M * Real.sqrt (Q * E * F) * Real.log x ^ K' *
          (Real.sqrt ‖dispE1 α c c' a N M Q E F S R (dispH1 ε x M Q E F S R)‖ +
            Real.sqrt ‖dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x‖)

theorem coreBound_of_partsU (h45 : Prop45U) (h47 : Lemma47) (h3 : E3BoundU) : CoreBound := by
  obtain ⟨ε₁, hε₁, H45⟩ := h45
  obtain ⟨ε₂, hε₂, H47⟩ := h47
  obtain ⟨ε₃, hε₃, H3⟩ := h3
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), ?_⟩
  intro ε hε hεlt c₀ hc₀ B K A hA
  have e1 : ε < ε₁ := lt_of_lt_of_le hεlt (min_le_left _ _)
  have e2 : ε < ε₂ := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : ε < ε₃ := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C, K', X₁, hX₁⟩ := H45 ε hε e1 c₀ hc₀ B K A hA
  obtain ⟨K₂, X₂, hX₂⟩ := H47 ε hε e2 c₀ hc₀
  obtain ⟨K₃, X₃, hX₃⟩ := H3 ε hε e3 c₀ hc₀
  set K₄ : ℝ := |K'| * c₀ * (Real.sqrt |K₂| + 3 * Real.sqrt |K₃|) with hK₄
  obtain ⟨X₄, hX₄⟩ := eventually_mul_log_rpow_le_rpow K₄ (K' + A) (ε / 10) (by positivity)
  refine ⟨C + 1, max (max X₁ X₂) (max (max X₃ X₄) 3), ?_⟩
  intro x hx N M Q E F S R a hs α β γ c c' hcf hsw
  have hx1 : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : X₃ ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx4 : X₄ ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)) hx
  have hx5 : (3 : ℝ) ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have hx0 : 0 < x := by linarith
  have hL : 1 < Real.log x := by
    rw [Real.lt_log_iff_exp_lt hx0]
    exact lt_of_lt_of_le (by have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith) hx5
  have hL0 : 0 < Real.log x := by linarith
  have hN := hs.hN
  have hM := hs.hM
  have hQ := hs.hQ
  have hE0 : 0 < E := by linarith [hs.hE]
  have hF0 : 0 < F := by linarith [hs.hF]
  have hP : 0 < Q * E * F := by positivity
  obtain ⟨Cl, hX₁'⟩ := hX₁ x hx1
  have hmain := hX₁' N M Q E F S R a hs α β γ c c' hcf hsw
  -- E₁
  have hE1 := hX₂ x hx2 N M Q E F S R a hs α β γ c c' hcf
  set u₁ : ℝ := Real.sqrt |K₂| * N * x ^ (-(ε / 2)) with hu₁
  have hu₁0 : 0 ≤ u₁ := by positivity
  have hb1 : Real.sqrt (Q * E * F) *
      Real.sqrt ‖dispE1 α c c' a N M Q E F S R (dispH1 ε x M Q E F S R)‖ ≤ u₁ := by
    apply sqrt_mul_sqrt_le hP hu₁0
    refine hE1.trans ?_
    rw [hu₁, mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), rpow_neg_sq hx0,
      Real.rpow_neg hx0.le]
    have : 2 * (ε / 2) = ε := by ring
    rw [this]
    have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
    rw [div_le_div_iff₀ (by positivity) hP]
    have : K₂ ≤ |K₂| := le_abs_self _
    field_simp
    nlinarith [sq_nonneg N, mul_pos hP hxe]
  -- E₂
  have hE3 := hX₃ x hx3 Cl N M Q E F S R a hs α β γ c c' hcf
  have hB3 : ∀ e ∈ dyadic E, ∀ f ∈ dyadic F,
      ‖dispE3 α c c' a e f N M Q S R (dispH2 ε x M Q E F S R) Cl x‖ ≤
        |K₃| * N ^ 2 / (Q * x ^ (ε / 4)) := by
    intro e he f hf
    refine (hE3 e he f hf).trans ?_
    gcongr
    exact le_abs_self _
  have hE2 := norm_dispE2_le hs.hE hs.hF (by positivity) hB3
  set u₂ : ℝ := 3 * Real.sqrt |K₃| * N * x ^ (-(ε / 10)) with hu₂
  have hu₂0 : 0 ≤ u₂ := by positivity
  have hb2 : Real.sqrt (Q * E * F) *
      Real.sqrt ‖dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x‖ ≤ u₂ := by
    apply sqrt_mul_sqrt_le hP hu₂0
    refine hE2.trans ?_
    rw [hu₂, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (abs_nonneg _), rpow_neg_sq hx0]
    have hEF := hs.hEF
    have hxe4 : 0 < x ^ (ε / 4) := Real.rpow_pos_of_pos hx0 _
    have key : E * F * (x ^ (ε / 4))⁻¹ ≤ x ^ (-(2 * (ε / 10))) := by
      calc E * F * (x ^ (ε / 4))⁻¹ ≤ x ^ (ε / 1000) * (x ^ (ε / 4))⁻¹ := by
            gcongr
        _ = x ^ (ε / 1000 + -(ε / 4)) := by
            rw [Real.rpow_add hx0, Real.rpow_neg hx0.le]
        _ ≤ x ^ (-(2 * (ε / 10))) := by
            apply Real.rpow_le_rpow_of_exponent_le (by linarith); linarith
    rw [le_div_iff₀ hP]
    calc 9 * (|K₃| * N ^ 2 / (Q * x ^ (ε / 4))) * (Q * E * F)
        = 9 * |K₃| * N ^ 2 * (E * F * (x ^ (ε / 4))⁻¹) := by
          field_simp
      _ ≤ 9 * |K₃| * N ^ 2 * x ^ (-(2 * (ε / 10))) := by
          gcongr
      _ = 3 ^ 2 * |K₃| * N ^ 2 * x ^ (-(2 * (ε / 10))) := by norm_num
  -- combine
  have hlogK : 0 ≤ Real.log x ^ K' := Real.rpow_nonneg hL0.le _
  have hu : u₁ + u₂ ≤ (Real.sqrt |K₂| + 3 * Real.sqrt |K₃|) * N * x ^ (-(ε / 10)) := by
    have hxx : x ^ (-(ε / 2)) ≤ x ^ (-(ε / 10)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    rw [hu₁, hu₂]
    have : Real.sqrt |K₂| * N * x ^ (-(ε / 2)) ≤ Real.sqrt |K₂| * N * x ^ (-(ε / 10)) := by
      gcongr
    nlinarith
  have hT : K' * M * Real.sqrt (Q * E * F) * Real.log x ^ K' *
      (Real.sqrt ‖dispE1 α c c' a N M Q E F S R (dispH1 ε x M Q E F S R)‖ +
        Real.sqrt ‖dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x‖) ≤
      x / Real.log x ^ A := by
    set s₁ := Real.sqrt ‖dispE1 α c c' a N M Q E F S R (dispH1 ε x M Q E F S R)‖
    set s₂ := Real.sqrt ‖dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x‖
    have hs0 : 0 ≤ s₁ + s₂ := by positivity
    have hsq : 0 ≤ Real.sqrt (Q * E * F) := Real.sqrt_nonneg _
    calc K' * M * Real.sqrt (Q * E * F) * Real.log x ^ K' * (s₁ + s₂)
        ≤ |K'| * M * Real.log x ^ K' * (Real.sqrt (Q * E * F) * s₁ +
            Real.sqrt (Q * E * F) * s₂) := by
          have : K' * M * Real.sqrt (Q * E * F) * Real.log x ^ K' * (s₁ + s₂) =
              K' * (M * Real.log x ^ K' * (Real.sqrt (Q * E * F) * s₁ +
                Real.sqrt (Q * E * F) * s₂)) := by ring
          rw [this, mul_assoc |K'|, mul_assoc |K'|]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |K'| * M * Real.log x ^ K' * (u₁ + u₂) := by
          gcongr
      _ ≤ |K'| * M * Real.log x ^ K' *
            ((Real.sqrt |K₂| + 3 * Real.sqrt |K₃|) * N * x ^ (-(ε / 10))) := by
          gcongr
      _ = |K'| * (Real.sqrt |K₂| + 3 * Real.sqrt |K₃|) * Real.log x ^ K' *
            (N * M) * x ^ (-(ε / 10)) := by ring
      _ ≤ |K'| * (Real.sqrt |K₂| + 3 * Real.sqrt |K₃|) * Real.log x ^ K' *
            (c₀ * x) * x ^ (-(ε / 10)) := by
          have := hs.hx₂
          have h0 : 0 ≤ |K'| * (Real.sqrt |K₂| + 3 * Real.sqrt |K₃|) * Real.log x ^ K' := by
            positivity
          have h1 : 0 ≤ x ^ (-(ε / 10)) := by positivity
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h0) h1
      _ = (K₄ * Real.log x ^ (K' + A)) * x ^ (-(ε / 10)) * x / Real.log x ^ A := by
          rw [hK₄, Real.rpow_add hL0]
          have : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL0 _
          field_simp
      _ ≤ x ^ (ε / 10) * x ^ (-(ε / 10)) * x / Real.log x ^ A := by
          gcongr
          exact hX₄ x hx4
      _ = x / Real.log x ^ A := by
          rw [← Real.rpow_add hx0]; simp
  calc ‖coreSum α β γ c c' N M Q E F S R a‖ ≤ C * x / Real.log x ^ A + x / Real.log x ^ A :=
        hmain.trans (by linarith)
    _ = (C + 1) * x / Real.log x ^ A := by ring


end

end Goldbach1745928.V7.Lichtman
