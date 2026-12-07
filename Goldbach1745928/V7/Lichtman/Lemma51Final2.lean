import Goldbach1745928.V7.Lichtman.Lemma51Final1

/-!
# Lemma 5.1, step E (part 2): one smooth piece, `|W₄| ≤ Φ · N²R²S³` (Lichtman (5.14)–(5.16))
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real Goldbach1745928.V7.Spectral

noncomputable section

/-- `B_t · J² ≤ 2560 K₂ c₀² T⁵ E³ x^ε n_sd (Z₂/x²) (N²R²S³)²`. -/
theorem BtJ_scale {N R S M Q x A H F T E nsd c₀ ε K₂ J Z₂ : ℝ} (hN : 0 < N) (hR : 0 < R)
    (hS : 1 ≤ S) (hM : 0 < M) (hQ : 0 < Q) (hx : 0 < x) (_hc₀ : 0 ≤ c₀) (hE : 0 ≤ E)
    (_hxε : 0 ≤ x ^ ε) (hn : 0 ≤ nsd) (hK₂ : 0 ≤ K₂) (hT : 0 ≤ T) (hH0 : 0 ≤ H) (hF0 : 0 ≤ F)
    (hH : H ≤ E * (Q * R ^ 2 * S ^ 2 / M)) (hF : F ≤ N / Q) (hxNM : x ≤ c₀ * (N * M))
    (hJ0 : 0 ≤ J) (hA : 0 ≤ A)
    (hJ : J ≤ K₂ * E * x ^ ε * nsd *
        (A ^ ((7 : ℝ) / 32) + (N * R / S) ^ (2 * ((7 : ℝ) / 32))) * (N ^ 2 * R ^ 2 * S ^ 5))
    (hZ : (A ^ ((7 : ℝ) / 32) + (N * R / S) ^ (2 * ((7 : ℝ) / 32))) * (N * R ^ 2 * S ^ 5 * Q) ≤
      2 * Z₂) :
    (1280 * T ^ 5 * H ^ 2 * S ^ 2 * F) * J ≤
      2560 * K₂ * c₀ ^ 2 * T ^ 5 * E ^ 3 * x ^ ε * nsd * (Z₂ / x ^ 2) *
        (N ^ 2 * R ^ 2 * S ^ 3) ^ 2 := by
  set Θ := A ^ ((7 : ℝ) / 32) + (N * R / S) ^ (2 * ((7 : ℝ) / 32))
  have hS0 : 0 < S := by linarith
  have hBt : 1280 * T ^ 5 * H ^ 2 * S ^ 2 * F ≤
      1280 * T ^ 5 * E ^ 2 * (Q * N * R ^ 4 * S ^ 6 / M ^ 2) := by
    have h2 : H ^ 2 ≤ (E * (Q * R ^ 2 * S ^ 2 / M)) ^ 2 := pow_le_pow_left₀ hH0 hH 2
    calc _ ≤ 1280 * T ^ 5 * (E * (Q * R ^ 2 * S ^ 2 / M)) ^ 2 * S ^ 2 * (N / Q) := by gcongr
      _ = _ := by field_simp
  have hBt0 : 0 ≤ 1280 * T ^ 5 * H ^ 2 * S ^ 2 * F := by positivity
  have hZ0 : 0 ≤ Z₂ := by
    have : 0 ≤ Θ * (N * R ^ 2 * S ^ 5 * Q) := by
      have : 0 ≤ Θ := by positivity
      positivity
    linarith
  have hx2 : x ^ 2 ≤ c₀ ^ 2 * (N * M) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hx.le hxNM 2
  calc (1280 * T ^ 5 * H ^ 2 * S ^ 2 * F) * J
      ≤ (1280 * T ^ 5 * E ^ 2 * (Q * N * R ^ 4 * S ^ 6 / M ^ 2)) *
          (K₂ * E * x ^ ε * nsd * Θ * (N ^ 2 * R ^ 2 * S ^ 5)) :=
        mul_le_mul hBt hJ hJ0 (by positivity)
    _ = 1280 * K₂ * T ^ 5 * E ^ 3 * x ^ ε * nsd * (N ^ 2 * R ^ 4 * S ^ 6 / M ^ 2) *
          (Θ * (N * R ^ 2 * S ^ 5 * Q)) := by ring
    _ ≤ 1280 * K₂ * T ^ 5 * E ^ 3 * x ^ ε * nsd * (N ^ 2 * R ^ 4 * S ^ 6 / M ^ 2) * (2 * Z₂) := by
        gcongr
    _ = 2560 * K₂ * T ^ 5 * E ^ 3 * x ^ ε * nsd * (Z₂ / x ^ 2) *
          (x ^ 2 * (N ^ 2 * R ^ 4 * S ^ 6 / M ^ 2)) := by
        field_simp; ring
    _ ≤ 2560 * K₂ * T ^ 5 * E ^ 3 * x ^ ε * nsd * (Z₂ / x ^ 2) *
          (c₀ ^ 2 * (N * M) ^ 2 * (N ^ 2 * R ^ 4 * S ^ 6 / M ^ 2)) := by gcongr
    _ = _ := by field_simp

theorem one_mem_smoothDivisors (a : ℤ) {M : ℝ} (hM : 1 ≤ M) : 1 ∈ smoothDivisors a M := by
  unfold smoothDivisors
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hM)⟩, ?_⟩
  simp

/-- The constant `K₂` of `J2bd_scale`. -/
def K2c (c₀ : ℝ) : ℝ := 447174 + 2947 + 8 * c₀

set_option maxHeartbeats 1600000 in
/-- **One smooth piece:** `|W₄| ≤ Φ · N²R²S³`. -/
theorem W4_piece_scale {K0 εT ε0 : ℝ} (hK0 : 0 ≤ K0) (hεT : 0 ≤ εT) (hε01 : 0 < ε0)
    (hε1 : ε0 ≤ 1) {Cst : ℝ} (hCst : 0 ≤ Cst)
    (h18 : ∀ C D N R S : ℝ, 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S →
      ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b →
      ∀ g : (Fin 5 → ℝ) → ℂ, Thm18Weight C D ε0 lB g → IsProdWeight g →
      ∀ a : ℤ, a ≠ 0 → QuintCoprime a b →
        ‖quintSum a 1 0 0 C D N R S b g‖ ≤
          Cst * (|(a : ℝ)| * (1 : ℕ) * C * D * N * R * S) ^ (εT + K0 * ε0) *
            ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b))
    (l : ℕ → ℂ) (hl : ∀ s, ‖l s‖ ≤ 1) (η : ℤ → ℂ) (hη : ∀ h, ‖η h‖ ≤ 1) {a : ℤ} (ha : a ≠ 0)
    {N R S M Q x H F T L E c₀ ε G Z₂ Xmax Tb Tc : ℝ}
    (hN : 1 ≤ N) (hR : 1 / 2 ≤ R) (hNR : 1 ≤ N * R) (hS : 1 ≤ S) (hM : 0 < M) (hQ : 0 < Q) (hx : 1 ≤ x) (hε : 0 ≤ ε)
    (hc₀ : 0 ≤ c₀) (hE : 1 ≤ E) (hH0 : 0 ≤ H) (hHS : H ≤ S) (hH : H ≤ E * (Q * R ^ 2 * S ^ 2 / M))
    (hF : F = N / Q) (hY1 : 1 ≤ F * (4 * H * S)) (hY5 : F * (4 * H * S) ≤ 5 * S ^ 2)
    (hT0 : 0 ≤ T) (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hLz : 4 * S ^ 2 ≤ L) (hL : 4 * H * S ≤ L) (hYL : 2 * (F * (4 * H * S)) ≤ L)
    (hA : |(a : ℝ)| ≤ x * x ^ ε) (hxNM : x ≤ c₀ * (N * M)) (hG : N * R ^ 2 * S / M ≤ G)
    (hZ : (|(a : ℝ)| ^ ((7 : ℝ) / 32) + (N * R / S) ^ (2 * ((7 : ℝ) / 32))) *
      (N * R ^ 2 * S ^ 5 * Q) ≤ 2 * Z₂)
    (hTb : 2 ≤ Tb) (hTb' : Tb ≤ 8 * (N * R)) (hTc : 2 ≤ Tc) (hTc' : Tc ≤ 16 * (N * R * S))
    (hX : |(a : ℝ)| * (4 / 5 * Tc) * (4 / 5 * Tb) * (F * (4 * H * S)) * S ^ 2 ≤ Xmax) :
    |W4 l η a S H F Tb Tc| ≤
      (8112 * T * E * G + 4 * (Cst * Xmax ^ (εT + K0 * ε0) *
        Real.sqrt (2560 * K2c c₀ * c₀ ^ 2 * T ^ 5 * E ^ 3 * x ^ ε *
          (smoothDivisors a (2 * (F * (4 * H * S)))).card * (Z₂ / x ^ 2)))) *
        (N ^ 2 * R ^ 2 * S ^ 3) := by
  set Y := F * (4 * H * S) with hYdef
  have hS0 : (0 : ℝ) < S := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  have hR0 : (0 : ℝ) < R := by linarith
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hxε : 1 ≤ x ^ ε := Real.one_le_rpow hx hε
  set P := N ^ 2 * R ^ 2 * S ^ 3
  have hP : 0 < P := by positivity
  -- k = 0 term
  have hHF : H * F ≤ E * (N * R ^ 2 * S ^ 2 / M) := by
    rw [hF]
    calc H * (N / Q) ≤ E * (Q * R ^ 2 * S ^ 2 / M) * (N / Q) := by gcongr
      _ = _ := by field_simp
  have k0 : 12 * H * F * ((S + 1) * T) * ((8 / 5 * Tb) * (8 / 5 * Tc)) ≤ 8112 * T * E * G * P := by
    have h1 : (8 / 5 * Tb) * (8 / 5 * Tc) ≤ (64 / 25 * 128) * (N ^ 2 * R ^ 2 * S) := by
      have := mul_le_mul hTb' hTc' (by linarith) (by positivity)
      nlinarith
    have h2 : (S + 1) * T ≤ 2 * S * T := by nlinarith
    have hG0 : 0 ≤ G := le_trans (by positivity) hG
    calc 12 * H * F * ((S + 1) * T) * ((8 / 5 * Tb) * (8 / 5 * Tc))
        = 12 * (H * F) * ((S + 1) * T) * ((8 / 5 * Tb) * (8 / 5 * Tc)) := by ring
      _ ≤ 12 * (E * (N * R ^ 2 * S ^ 2 / M)) * (2 * S * T) *
          ((64 / 25 * 128) * (N ^ 2 * R ^ 2 * S)) := by gcongr
      _ = 12 * 2 * (64 / 25 * 128) * T * E * (N * R ^ 2 * S / M) * P := by
          simp only [P]; field_simp
      _ ≤ 8112 * T * E * G * P := by
          have hTE : 0 ≤ 12 * 2 * (64 / 25 * 128) * T * E := by positivity
          have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG hTE) hP.le
          have hTEGP : 0 ≤ T * E * G * P := by positivity
          have h4 : 12 * 2 * (64 / 25 * 128) * T * E * G * P ≤ 8112 * T * E * G * P := by
            have e1 : 12 * 2 * (64 / 25 * 128) * T * E * G * P =
                (12 * 2 * (64 / 25 * 128)) * (T * E * G * P) := by ring
            have e2 : 8112 * T * E * G * P = 8112 * (T * E * G * P) := by ring
            rw [e1, e2]
            exact mul_le_mul_of_nonneg_right (by norm_num) hTEGP
          linarith
  -- k ≠ 0 term
  set nsd := ((smoothDivisors a (2 * Y)).card : ℝ)
  have hn1 : 1 ≤ nsd := by
    have h2Y : (1 : ℝ) ≤ 2 * Y := by linarith only [hY1]
    have hmem := one_mem_smoothDivisors a h2Y
    have : 0 < (smoothDivisors a (2 * Y)).card := Finset.card_pos.mpr ⟨1, hmem⟩
    simp only [nsd]
    exact_mod_cast this
  have hA1 : 1 ≤ |(a : ℝ)| := by
    have : (1 : ℤ) ≤ |a| := Int.one_le_abs ha
    exact_mod_cast this
  have hYE : Y ≤ 4 * E * (N * R ^ 2 * S ^ 3 / M) := by
    have : Y = 4 * S * (H * F) := by rw [hYdef]; ring
    rw [this]
    calc 4 * S * (H * F) ≤ 4 * S * (E * (N * R ^ 2 * S ^ 2 / M)) := by gcongr
      _ = _ := by field_simp
  have hJ := J2bd_scale (C := 4 / 5 * Tc) (D := 4 / 5 * Tb) (nsd := nsd) hN0 hR0 hS hM
    (by linarith) hc₀ hE hxε hn1 hA1 hA hxNM (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hY5 hYE
  have hK2 : (0 : ℝ) ≤ 447174 + 2947 + 8 * c₀ := by positivity
  have hBJ := BtJ_scale (T := T) (Z₂ := Z₂) (E := E) (ε := ε) (nsd := nsd) (x := x)
    (K₂ := 447174 + 2947 + 8 * c₀) (A := |(a : ℝ)|) hN0 hR0 hS hM hQ (by linarith) hc₀
    (by linarith) (by linarith) (by linarith) hK2 hT0 hH0 hF0 hH hF.le hxNM
    (by unfold J2bd; positivity) (abs_nonneg _) hJ hZ
  have hsq : Real.sqrt ((1280 * T ^ 5 * H ^ 2 * S ^ 2 * F) *
      J2bd (7 / 32) |(a : ℝ)| (4 / 5 * Tc) (4 / 5 * Tb) Y (2 * S ^ 2) nsd) ≤
      Real.sqrt (2560 * K2c c₀ * c₀ ^ 2 * T ^ 5 * E ^ 3 * x ^ ε * nsd * (Z₂ / x ^ 2)) * P := by
    have : (2560 * K2c c₀ * c₀ ^ 2 * T ^ 5 * E ^ 3 * x ^ ε * nsd * (Z₂ / x ^ 2)) * P ^ 2 =
        2560 * (447174 + 2947 + 8 * c₀) * c₀ ^ 2 * T ^ 5 * E ^ 3 * x ^ ε * nsd * (Z₂ / x ^ 2) *
          (N ^ 2 * R ^ 2 * S ^ 3) ^ 2 := by simp only [K2c, P]
    rw [← Real.sqrt_sq hP.le, ← Real.sqrt_mul' _ (by positivity), this]
    exact Real.sqrt_le_sqrt hBJ
  have hXe : (|(a : ℝ)| * (4 / 5 * Tc) * (4 / 5 * Tb) * Y * S ^ 2) ^ (εT + K0 * ε0) ≤
      Xmax ^ (εT + K0 * ε0) := Real.rpow_le_rpow (by positivity) hX (by positivity)
  have hXm : 0 ≤ Xmax := le_trans (by positivity) hX
  have hXm' : 0 ≤ Cst * Xmax ^ (εT + K0 * ε0) := mul_nonneg hCst (Real.rpow_nonneg hXm _)
  have hk0 := mul_le_mul (mul_le_mul_of_nonneg_left hXe hCst) hsq (Real.sqrt_nonneg _) hXm'
  have hW := W4_le hK0 hεT hε01 hε1 hCst h18 l hl η hη ha hS hH0 hHS hF0 hT0 hT hLz
    (by linarith only [hYL, hY1]) hL hY1 le_rfl hYL hTb hTc
  refine hW.trans (le_trans (add_le_add k0 (mul_le_mul_of_nonneg_left hk0 (by norm_num)))
    (le_of_eq ?_))
  ring

end

end Goldbach1745928.V7.Lichtman
