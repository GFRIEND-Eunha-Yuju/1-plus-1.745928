import Goldbach1745928.V7.Lichtman.Lemma51KNe0

/-!
# Lemma 5.1, steps B + C: bound for one smooth piece `W₄(T_b, T_c)`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real Goldbach1745928.V7.Spectral

noncomputable section

open scoped Classical

theorem card_Icc_floor_le {X : ℝ} (hX : 0 ≤ X) : ((Icc 1 ⌊X⌋₊).card : ℝ) ≤ X := by
  rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le hX

theorem norm_eC (t : ℝ) : ‖eC t‖ = 1 := by
  unfold eC
  rw [show (2 * (π : ℂ) * Complex.I * (t : ℂ)) = ((2 * π * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_Vyz_le (a : ℤ) {Tb Tc : ℝ} (hTb : 0 ≤ Tb) (hTc : 0 ≤ Tc) (y : ℤ) (z : ℕ) :
    ‖Vyz a Tb Tc y z‖ ≤ (8 / 5 * Tb) * (8 / 5 * Tc) := by
  unfold Vyz
  refine (norm_sum_le _ _).trans ?_
  have hb := card_Icc_floor_le (X := 2 * (4 / 5 * Tb)) (by positivity)
  have hc := card_Icc_floor_le (X := 2 * (4 / 5 * Tc)) (by positivity)
  have : ∀ b ∈ Icc 1 ⌊2 * (4 / 5 * Tb)⌋₊, ‖∑ c ∈ Icc 1 ⌊2 * (4 / 5 * Tc)⌋₊,
      (if (z * b).Coprime c then
        (gbc Tb Tc b c : ℂ) * eC (((a * y : ℤ) : ℝ) * invMod (z * b) c / (c : ℕ)) else 0)‖ ≤
      (8 / 5 * Tc) := by
    intro b _
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (by linarith : ((Icc 1 ⌊2 * (4 / 5 * Tc)⌋₊).card : ℝ) ≤ 8 / 5 * Tc)
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum (fun c _ => ?_)
    split_ifs
    · rw [norm_mul, norm_eC, mul_one, Complex.norm_real]
      unfold gbc
      rw [Real.norm_of_nonneg (mul_nonneg (bumpT_nonneg _ _) (bumpT_nonneg _ _))]
      have := bumpT_le_one Tb b; have := bumpT_le_one Tc c
      have := bumpT_nonneg Tb b
      simp only [Nat.cast_one]
      nlinarith
    · simp
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- **The `k = 0` part.** -/
theorem kzero_part_le (l : ℕ → ℂ) (hl : ∀ s, ‖l s‖ ≤ 1) (η : ℤ → ℂ) (hη : ∀ h, ‖η h‖ ≤ 1) (a : ℤ) {S H F Tb Tc T : ℝ}
    (hS : 1 ≤ S) (hH : 0 ≤ H) (hF : 0 ≤ F) (hTb : 0 ≤ Tb) (hTc : 0 ≤ Tc)
    (hT0 : 0 ≤ T) (hT : ∀ s ∈ dyadic S, (s.divisors.card : ℝ) ≤ T) :
    ‖∑ t ∈ (tupSet S H F).filter (fun t => tK t = 0), tCoef l η a t * Vyz a Tb Tc 0 (t.1 * t.2.1)‖ ≤
      12 * H * F * ((S + 1) * T) * ((8 / 5 * Tb) * (8 / 5 * Tc)) := by
  refine (norm_sum_le _ _).trans ?_
  have hV : 0 ≤ (8 / 5 * Tb) * (8 / 5 * Tc) := by positivity
  have h1 : ∀ t ∈ (tupSet S H F).filter (fun t => tK t = 0),
      ‖tCoef l η a t * Vyz a Tb Tc 0 (t.1 * t.2.1)‖ ≤ (8 / 5 * Tb) * (8 / 5 * Tc) := by
    intro t _
    rw [norm_mul]
    have := norm_tCoef_le l hl η hη a t
    have := norm_Vyz_le a hTb hTc 0 (t.1 * t.2.1)
    nlinarith [norm_nonneg (tCoef l η a t), norm_nonneg (Vyz a Tb Tc 0 (t.1 * t.2.1))]
  refine (Finset.sum_le_sum h1).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hV
  -- the count
  have hcount : (((tupSet S H F).filter (fun t => tK t = 0)).card : ℝ) =
      (∑ s₁ ∈ dyadic S, ∑ s₂ ∈ dyadic S, ∑ h₁ ∈ hRange H, ∑ h₂ ∈ hRange H,
        (if kOf s₁ s₂ h₁ h₂ = 0 then (1 : ℝ) else 0)) * (hRange F).card := by
    rw [Finset.card_filter, Nat.cast_sum]
    unfold tupSet
    simp only [Finset.sum_product, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ =>
      Finset.sum_congr rfl (fun h₁ _ => Finset.sum_congr rfl (fun h₂ _ => ?_))))
    unfold tK
    simp only
    split_ifs <;> simp
  rw [hcount]
  have hk := kzero_count_le hS hH (S := S)
  have hτ : ∑ s₁ ∈ dyadic S, (s₁.divisors.card : ℝ) ≤ (S + 1) * T := by
    refine (Finset.sum_le_sum hT).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_dyadic_le (by linarith)) hT0
  have hF2 := card_hRange_le hF
  have h6 : 0 ≤ 6 * H * ∑ s₁ ∈ dyadic S, (s₁.divisors.card : ℝ) := by positivity
  calc _ ≤ (6 * H * ∑ s₁ ∈ dyadic S, (s₁.divisors.card : ℝ)) * (2 * F) :=
        mul_le_mul hk hF2 (by positivity) h6
    _ ≤ (6 * H * ((S + 1) * T)) * (2 * F) := by gcongr
    _ = _ := by ring

theorem J2bd_mono {θ A C D Y Z Z' nsd : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hZZ : Z ≤ Z') (hn : 0 ≤ nsd) :
    J2bd θ A C D Y Z nsd ≤ J2bd θ A C D Y Z' nsd := by
  unfold J2bd
  have hZ' : 0 ≤ Z' := le_trans hZ hZZ
  have e1 : C * (Y + Z) * (C + D * Z) ≤ C * (Y + Z') * (C + D * Z') := by
    gcongr
  have e2 : A * Y * Z ≤ A * Y * Z' := by gcongr
  have e3 : (C * D * Real.sqrt Z) ^ (2 * θ) ≤ (C * D * Real.sqrt Z') ^ (2 * θ) :=
    Real.rpow_le_rpow (by positivity) (by gcongr) (by linarith)
  have e4 : (Y + Z) ^ (1 - θ) ≤ (Y + Z') ^ (1 - θ) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have e5 : (C + D * Z) ^ (1 - 2 * θ) ≤ (C + D * Z') ^ (1 - 2 * θ) :=
    Real.rpow_le_rpow (by positivity) (by gcongr) (by linarith)
  have e6 : D ^ 2 * Y * Z ≤ D ^ 2 * Y * Z' := by gcongr
  have p1 : 0 ≤ nsd * A ^ θ := by positivity
  gcongr

/-- **Bound for one smooth piece `W₄(T_b,T_c)`.** -/
theorem W4_le {K0 ε ε0 : ℝ} (hK0 : 0 ≤ K0) (hε : 0 ≤ ε) (hε01 : 0 < ε0) (hε1 : ε0 ≤ 1)
    {Cst : ℝ} (hCst : 0 ≤ Cst)
    (h18 : ∀ C D N R S : ℝ, 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S →
      ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b →
      ∀ g : (Fin 5 → ℝ) → ℂ, Thm18Weight C D ε0 lB g → IsProdWeight g →
      ∀ a : ℤ, a ≠ 0 → QuintCoprime a b →
        ‖quintSum a 1 0 0 C D N R S b g‖ ≤
          Cst * (|(a : ℝ)| * (1 : ℕ) * C * D * N * R * S) ^ (ε + K0 * ε0) *
            ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b))
    (l : ℕ → ℂ) (hl : ∀ s, ‖l s‖ ≤ 1) (η : ℤ → ℂ) (hη : ∀ h, ‖η h‖ ≤ 1) {a : ℤ} (ha : a ≠ 0) {S H F L T : ℝ}
    (hS : 1 ≤ S) (hH : 0 ≤ H) (hHS : H ≤ S) (hF : 0 ≤ F) (hT0 : 0 ≤ T)
    (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hLz : 4 * S ^ 2 ≤ L) (hLy : F * (4 * H * S) ≤ L) (hL : 4 * H * S ≤ L)
    {Y Tb Tc : ℝ} (hY : 1 ≤ Y) (hYF : F * (4 * H * S) ≤ Y) (hYL : 2 * Y ≤ L)
    (hTb : 2 ≤ Tb) (hTc : 2 ≤ Tc) :
    |W4 l η a S H F Tb Tc| ≤
      12 * H * F * ((S + 1) * T) * ((8 / 5 * Tb) * (8 / 5 * Tc)) +
      4 * (Cst * (|(a : ℝ)| * (4 / 5 * Tc) * (4 / 5 * Tb) * Y * S ^ 2) ^ (ε + K0 * ε0) *
        Real.sqrt ((1280 * T ^ 5 * H ^ 2 * S ^ 2 * F) *
          J2bd (7 / 32) |(a : ℝ)| (4 / 5 * Tc) (4 / 5 * Tb) Y (2 * S ^ 2)
            (smoothDivisors a (2 * Y)).card)) := by
  have hS0 : (0 : ℝ) < S := by linarith
  rw [← Real.norm_eq_abs, ← Complex.norm_real, W4_split]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine kzero_part_le l hl η hη a hS hH hF (by linarith) (by linarith) hT0 (fun s hs => ?_)
    have hs' := (mem_dyadic hS0.le).mp hs
    refine hT s (by have : (0:ℝ) < s := by linarith [hs'.1]
                    exact_mod_cast this) ?_
    nlinarith [hs'.2]
  rw [kne0_split l η a hS hH hF hYF (fun p => Vyz a Tb Tc p.1 p.2)]
  set e := ε + K0 * ε0
  have he : 0 ≤ e := by positivity
  set QB := Cst * (|(a : ℝ)| * (4 / 5 * Tc) * (4 / 5 * Tb) * Y * S ^ 2) ^ e *
        Real.sqrt ((1280 * T ^ 5 * H ^ 2 * S ^ 2 * F) *
          J2bd (7 / 32) |(a : ℝ)| (4 / 5 * Tc) (4 / 5 * Tb) Y (2 * S ^ 2)
            (smoothDivisors a (2 * Y)).card)
  have hRz : ∀ Rz : ℝ, 1 ≤ Rz → Rz ≤ 2 * S ^ 2 → Rz * (1 / 2) ≤ S ^ 2 → ∀ σ : ℤ,
      σ = 1 ∨ σ = -1 →
      ‖Qpart (bYZ l η a S H F) (fun p => Vyz a Tb Tc p.1 p.2) σ Y Rz‖ ≤ QB := by
    intro Rz hRz1 hRz2 hRz3 σ hσ
    refine (Qpart_le hε01 hε1 hCst h18 l hl η hη ha hS0 hH hHS hF hT0 hT hLz hLy hL hσ hY hYL hRz1
      hTb hTc).trans ?_
    have hX : 0 ≤ |(a : ℝ)| * (4 / 5 * Tc) * (4 / 5 * Tb) * Y := by positivity
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ he)
      hCst) (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _) (by positivity)
    · rw [mul_assoc _ Rz]; exact mul_le_mul_of_nonneg_left hRz3 hX
    · refine mul_le_mul_of_nonneg_left (J2bd_mono (by norm_num) (by norm_num) (abs_nonneg _)
        (by linarith) (by linarith) (by linarith) (by linarith) hRz2 (by positivity))
        (by positivity)
  have h1 := hRz (S ^ 2) (by nlinarith) (by nlinarith) (by nlinarith) 1 (Or.inl rfl)
  have h2 := hRz (2 * S ^ 2) (by nlinarith) le_rfl (by linarith) 1 (Or.inl rfl)
  have h3 := hRz (S ^ 2) (by nlinarith) (by nlinarith) (by nlinarith) (-1) (Or.inr rfl)
  have h4 := hRz (2 * S ^ 2) (by nlinarith) le_rfl (by linarith) (-1) (Or.inr rfl)
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (‖Qpart (bYZ l η a S H F) (fun p => Vyz a Tb Tc p.1 p.2) 1 Y (S ^ 2)‖ +
          ‖Qpart (bYZ l η a S H F) (fun p => Vyz a Tb Tc p.1 p.2) 1 Y (2 * S ^ 2)‖) +
        (‖Qpart (bYZ l η a S H F) (fun p => Vyz a Tb Tc p.1 p.2) (-1) Y (S ^ 2)‖ +
          ‖Qpart (bYZ l η a S H F) (fun p => Vyz a Tb Tc p.1 p.2) (-1) Y (2 * S ^ 2)‖) :=
        add_le_add (norm_add_le _ _) (norm_add_le _ _)
    _ ≤ _ := by linarith

end

end Goldbach1745928.V7.Lichtman
