import Goldbach1745928.V7.Lichtman.Dispersion

/-!
# Lichtman Prop 5.2: assembly of the dispersion chain

`coreBound_of_parts : Prop45 → Lemma47 → E3Bound → CoreBound` (proved here).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- `C (log x)^k ≤ x^δ` for large `x`. -/
theorem eventually_mul_log_rpow_le_rpow (C k δ : ℝ) (hδ : 0 < δ) :
    ∃ X : ℝ, ∀ x : ℝ, X ≤ x → C * Real.log x ^ k ≤ x ^ δ := by
  have h := (isLittleO_log_rpow_rpow_atTop k hδ)
  have h2 := h.bound (c := 1 / (|C| + 1)) (by positivity)
  rw [Filter.eventually_atTop] at h2
  obtain ⟨X, hX⟩ := h2
  refine ⟨max X 2, fun x hx => ?_⟩
  have hx2 : 2 ≤ x := le_of_max_le_right hx
  have hxX : X ≤ x := le_of_max_le_left hx
  have hb := hX x hxX
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hb
  have hpos : 0 ≤ Real.log x ^ k := Real.rpow_nonneg hlog.le _
  have hC : C * Real.log x ^ k ≤ (|C| + 1) * Real.log x ^ k := by
    have : C ≤ |C| + 1 := by linarith [le_abs_self C]
    exact mul_le_mul_of_nonneg_right this hpos
  calc C * Real.log x ^ k ≤ (|C| + 1) * Real.log x ^ k := hC
    _ ≤ (|C| + 1) * (1 / (|C| + 1) * x ^ δ) := by gcongr
    _ = x ^ δ := by field_simp

/-- Number of elements of a dyadic block. -/
theorem card_dyadic_le {E : ℝ} (hE : 0 ≤ E) : ((dyadic E).card : ℝ) ≤ E + 1 := by
  unfold dyadic
  rw [Nat.card_Ioc]
  have h1 : (⌊2 * E⌋₊ : ℝ) ≤ 2 * E := Nat.floor_le (by linarith)
  have h2 : E - 1 < (⌊E⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one E
    linarith
  rcases le_total ⌊2 * E⌋₊ ⌊E⌋₊ with h | h
  · rw [Nat.sub_eq_zero_of_le h]; simp; linarith
  · rw [Nat.cast_sub h]; linarith

/-- `#dyadic Q ≤ 2Q` for `Q ≥ 1/2` (for `Q < 1`, `dyadic Q = {1}`). -/
theorem card_dyadic_le_two {Q : ℝ} (hQ : 1 / 2 ≤ Q) : ((dyadic Q).card : ℝ) ≤ 2 * Q := by
  rcases le_or_gt 1 Q with h | h
  · have := card_dyadic_le (show 0 ≤ Q by linarith); linarith
  · have e1 : ⌊Q⌋₊ = 0 := Nat.floor_eq_zero.mpr h
    have e2 : ⌊2 * Q⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]; constructor <;> push_cast <;> linarith
    unfold dyadic; rw [e1, e2]; simp; linarith

/-- `∑_{e∼E} 1/e ≤ 3` for `E ≥ 1/2`. -/
theorem sum_dyadic_inv_le {E : ℝ} (hE : 1 / 2 ≤ E) :
    ∑ e ∈ dyadic E, (1 : ℝ) / e ≤ 3 := by
  have hE0 : 0 < E := by linarith
  calc ∑ e ∈ dyadic E, (1 : ℝ) / e ≤ ∑ _e ∈ dyadic E, 1 / E := by
        apply sum_le_sum
        intro e he
        have := ((mem_dyadic hE0.le).mp he).1
        exact one_div_le_one_div_of_le hE0 this.le
    _ = (dyadic E).card * (1 / E) := by simp
    _ ≤ (E + 1) * (1 / E) := by
        gcongr; exact card_dyadic_le hE0.le
    _ = 1 + 1 / E := by field_simp
    _ ≤ 3 := by
        have : 1 / E ≤ 2 := by
          rw [div_le_iff₀ hE0]; linarith
        linarith

/-- `‖E₂‖ ≤ 9 sup ‖E₃‖`. -/
theorem norm_dispE2_le {α : ℕ → ℝ} {c c' : ℕ → ℕ → ℝ} {a : ℤ}
    {N M Q E F S R H Cl x B : ℝ} (hE : 1 / 2 ≤ E) (hF : 1 / 2 ≤ F) (hB : 0 ≤ B)
    (h3 : ∀ e ∈ dyadic E, ∀ f ∈ dyadic F, ‖dispE3 α c c' a e f N M Q S R H Cl x‖ ≤ B) :
    ‖dispE2 α c c' a N M Q E F S R H Cl x‖ ≤ 9 * B := by
  have hE0 : 0 < E := by linarith
  have hF0 : 0 < F := by linarith
  unfold dispE2
  calc ‖∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
          (1 / ((e * f : ℕ) : ℂ)) * dispE3 α c c' a e f N M Q S R H Cl x‖
      ≤ ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
          ‖(1 / ((e * f : ℕ) : ℂ)) * dispE3 α c c' a e f N M Q S R H Cl x‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ((1 : ℝ) / e) * ((1 : ℝ) / f) * B := by
        apply sum_le_sum; intro e he; apply sum_le_sum; intro f hf
        rw [norm_mul]
        have hne : (e * f : ℕ) ≠ 0 := by
          have h1 := ((mem_dyadic hE0.le).mp he).1
          have h2 := ((mem_dyadic hF0.le).mp hf).1
          have : 0 < e := by exact_mod_cast (lt_trans hE0 h1)
          have : 0 < f := by exact_mod_cast (lt_trans hF0 h2)
          positivity
        have : ‖(1 / ((e * f : ℕ) : ℂ))‖ = (1 : ℝ) / e * (1 / f) := by
          rw [norm_div, norm_one, Complex.norm_natCast]; push_cast; field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left (h3 e he f hf) (by positivity)
    _ = (∑ e ∈ dyadic E, (1 : ℝ) / e) * (∑ f ∈ dyadic F, (1 : ℝ) / f) * B := by
        rw [sum_mul, sum_mul]
        apply sum_congr rfl; intro e _
        rw [mul_sum, sum_mul]
    _ ≤ 3 * 3 * B := by
        have h1 := sum_dyadic_inv_le hE
        have h2 := sum_dyadic_inv_le hF
        have h0 : 0 ≤ ∑ f ∈ dyadic F, (1 : ℝ) / f := sum_nonneg fun _ _ => by positivity
        have h0' : 0 ≤ ∑ e ∈ dyadic E, (1 : ℝ) / e := sum_nonneg fun _ _ => by positivity
        have := mul_le_mul h1 h2 h0 (by norm_num)
        exact mul_le_mul_of_nonneg_right this hB
    _ = 9 * B := by ring

/-- `Y ≤ u²/P`, `P > 0`, `u ≥ 0` ⟹ `√P √Y ≤ u`. -/
theorem sqrt_mul_sqrt_le {P Y u : ℝ} (hP : 0 < P) (hu : 0 ≤ u) (hY : Y ≤ u ^ 2 / P) :
    Real.sqrt P * Real.sqrt Y ≤ u := by
  rw [← Real.sqrt_mul hP.le]
  have : P * Y ≤ u ^ 2 := by
    have := mul_le_mul_of_nonneg_left hY hP.le
    rwa [mul_div_cancel₀ _ hP.ne'] at this
  calc Real.sqrt (P * Y) ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt this
    _ = u := Real.sqrt_sq hu

/-- `(x^{-t})² = x^{-2t}` -/
theorem rpow_neg_sq {x t : ℝ} (hx : 0 < x) : (x ^ (-t)) ^ 2 = x ^ (-(2 * t)) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; congr 1; push_cast; ring

/-- **Assembly**: Prop 4.5 + Lemma 4.7 + (Lemma 4.6 + Lemma 5.1) give the core estimate. -/
theorem coreBound_of_parts (h45 : Prop45) (h47 : Lemma47) (h3 : E3Bound) : CoreBound := by
  obtain ⟨ε₁, hε₁, H45⟩ := h45
  obtain ⟨ε₂, hε₂, H47⟩ := h47
  obtain ⟨ε₃, hε₃, H3⟩ := h3
  refine ⟨min ε₁ (min ε₂ ε₃), lt_min hε₁ (lt_min hε₂ hε₃), ?_⟩
  intro ε hε hεlt c₀ hc₀ B K A hA
  have e1 : ε < ε₁ := lt_of_lt_of_le hεlt (min_le_left _ _)
  have e2 : ε < ε₂ := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : ε < ε₃ := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Cl, C, K', X₁, hX₁⟩ := H45 ε hε e1 c₀ hc₀ B K A hA
  obtain ⟨K₂, X₂, hX₂⟩ := H47 ε hε e2 c₀ hc₀
  obtain ⟨K₃, X₃, hX₃⟩ := H3 ε hε e3 c₀ hc₀ Cl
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
  have hmain := hX₁ x hx1 N M Q E F S R a hs α β γ c c' hcf hsw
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
  have hE3 := hX₃ x hx3 N M Q E F S R a hs α β γ c c' hcf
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
