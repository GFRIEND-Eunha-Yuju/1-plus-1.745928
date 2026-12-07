import Goldbach1745928.V7.Transfer.LargeMobSWIdent
import MathlibNt.AnalyticNumberTheory.BombieriVinogradov.Bombieri1965Richert418Unconditional
import MathlibNt.AnalyticNumberTheory.LargeSieve.VonMangoldtConductorCorrection
import MathlibNt.AnalyticNumberTheory.LargeSieve.ConductorChangeLevelLedger

/-!
# Siegel–Walfisz for `ψ(t, χ)`, every nonprincipal `χ` of small modulus

From goldbach-lean `nonprincipalPrimitivePsiSiegelWalfiszSource` (primitive characters),
via the conductor change-of-level correction (prime powers dividing `q`).
-/

open Finset Filter AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Transfer.MobSW

theorem Mf_lamChi_eq_int {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) :
    Mf (lamChi χ) N =
      ∑ n ∈ Finset.Icc ((0 : ℤ) + 1) (0 + (N : ℤ)), vonMangoldtIntegerCoeff n * χ (n : ZMod q) := by
  have hI : Finset.Icc ((0 : ℤ) + 1) (0 + (N : ℤ)) = (Ioc 0 N).image (fun n : ℕ => (n : ℤ)) := by
    ext z; simp only [mem_Icc, mem_image, mem_Ioc]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨z.toNat, by omega, by omega⟩
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; omega
  rw [hI, Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
  unfold Mf lamChi vonMangoldtIntegerCoeff
  simp

theorem norm_Mf_lamChi_sq_le {q : ℕ} (hq : 0 < q) (χ : DirichletCharacter ℂ q) (N : ℕ) :
    ‖Mf (lamChi χ) N‖ ^ 2 ≤
      2 * (primitivePrefixAmplitude vonMangoldtIntegerCoeff N χ.conductor
          (conductorPrimitiveCharacter χ) ^ 2 +
        (2 * (Nat.log2 q : ℝ) * (Nat.log2 N + 1 : ℝ) * Real.log (N : ℝ)) ^ 2) := by
  have h1 : ‖Mf (lamChi χ) N‖ ^ 2 ≤ characterPrefixMaxSquare χ vonMangoldtIntegerCoeff 0 N := by
    rw [Mf_lamChi_eq_int]
    unfold characterPrefixMaxSquare
    exact Finset.le_max' _ _ (mem_image_of_mem (fun y => characterPrefixSquare χ _ 0 y)
      (mem_range.mpr (Nat.lt_succ_self N)))
  refine h1.trans ((characterPrefixMaxSquare_le_conductor_add_error χ _ 0 N).trans ?_)
  rw [primitivePrefixAmplitude_sq]
  have := vonMangoldt_conductorErrorPrefixMaxSquare_le hq χ N
  linarith

/-- Eventual `6 (log N)^m ≤ N`. -/
theorem log_pow_le_eventually (m : ℕ) :
    ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → 6 * Real.log N ^ m ≤ N := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := m)).bound (by norm_num : (0 : ℝ) < 1 / 6)
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp h
  refine ⟨max x₀ 1, fun N hN => ?_⟩
  have := hx₀ N (le_trans (le_max_left _ _) hN)
  have hN1 : (1 : ℝ) ≤ N := le_trans (le_max_right _ _) hN
  have hl : 0 ≤ Real.log N := Real.log_nonneg hN1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hl _), id,
    abs_of_nonneg (by linarith)] at this
  linarith

theorem log2_le_two_log (N : ℕ) (hN : N ≠ 0) : (Nat.log2 N : ℝ) ≤ 2 * Real.log N := by
  have h := Nat.log2_self_le hN
  have h' : ((2 ^ Nat.log2 N : ℕ) : ℝ) ≤ N := by exact_mod_cast h
  have hl := Real.log_le_log (by positivity) h'
  push_cast at hl
  rw [Real.log_pow] at hl
  have := Real.log_two_gt_d9
  have hk : (0 : ℝ) ≤ Nat.log2 N := Nat.cast_nonneg _
  nlinarith

/-- **ψ-input**: `|ψ(t, χ)| ≤ K t / (log t)^D` for nonprincipal `χ` mod `q ≤ (log t)^C`. -/
theorem psi_bound (C D : ℕ) : ∃ K T₀ : ℝ, 0 ≤ K ∧ ∀ t : ℕ, T₀ ≤ t → ∀ q : ℕ, 1 ≤ q →
    ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → (q : ℝ) ≤ Real.log t ^ C →
      ‖Mf (lamChi χ) t‖ ≤ K * t / Real.log t ^ D := by
  obtain ⟨K₀, hK₀, hev⟩ := Bombieri1965Richert418.nonprincipalPrimitivePsiSiegelWalfiszSource C D
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
  obtain ⟨N₂, hN₂⟩ := log_pow_le_eventually (C + D + 2)
  refine ⟨2 * (K₀ + 1), max (max (N₁ : ℝ) N₂) 3, by positivity, ?_⟩
  intro t ht q hq χ hχ hqt
  have : NeZero q := ⟨by omega⟩
  have ht3 : (3 : ℝ) ≤ t := le_trans (le_max_right _ _) ht
  have htN₁ : N₁ ≤ t := by
    have : (N₁ : ℝ) ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    exact_mod_cast this
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ t := by linarith
    exact_mod_cast this
  set L := Real.log t with hLdef
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hd0 : χ.conductor ≠ 0 := DirichletCharacter.conductor_ne_zero χ
  have hd1 : χ.conductor ≠ 1 := fun h => hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h)
  have hdq : χ.conductor ≤ q := Nat.le_of_dvd (by omega) (DirichletCharacter.conductor_dvd_level χ)
  have hdT : χ.conductor ∈ Icc 2 (logConductorThreshold t C) := by
    refine mem_Icc.mpr ⟨by omega, ?_⟩
    unfold logConductorThreshold
    apply Nat.le_floor
    exact le_trans (by exact_mod_cast hdq) hqt
  have hamp := hN₁ t htN₁ ht2 χ.conductor hdT (conductorPrimitiveCharacter χ)
    (primitiveCharacter_ne_one_of_two_le (by omega) _)
  have hsq := norm_Mf_lamChi_sq_le (by omega) χ t
  set B := (t : ℝ) / L ^ D with hB
  have hLD : 0 < L ^ D := by positivity
  have hB0 : 0 ≤ B := by positivity
  set E := 2 * (Nat.log2 q : ℝ) * (Nat.log2 t + 1 : ℝ) * L
  have hE0 : 0 ≤ E := by positivity
  have hEB : E ≤ B := by
    have h1 : (Nat.log2 q : ℝ) ≤ L ^ C := le_trans (by exact_mod_cast Nat.log2_le_self q) hqt
    have h2 : (Nat.log2 t + 1 : ℝ) ≤ 3 * L := by
      have := log2_le_two_log t (by omega); linarith
    have h3 : E ≤ 6 * L ^ (C + 2) := by
      have : E ≤ 2 * L ^ C * (3 * L) * L := by
        have := mul_le_mul h1 h2 (by positivity) (by positivity)
        have h0 : (0 : ℝ) ≤ 2 * L := by positivity
        calc E = 2 * L * ((Nat.log2 q : ℝ) * (Nat.log2 t + 1 : ℝ)) := by ring
          _ ≤ 2 * L * (L ^ C * (3 * L)) := mul_le_mul_of_nonneg_left this h0
          _ = _ := by ring
      calc E ≤ _ := this
        _ = 6 * L ^ (C + 2) := by ring
    have h4 := hN₂ t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht)
    rw [hB, le_div_iff₀ hLD]
    calc E * L ^ D ≤ 6 * L ^ (C + 2) * L ^ D := mul_le_mul_of_nonneg_right h3 hLD.le
      _ = 6 * L ^ (C + D + 2) := by ring
      _ ≤ t := h4
  have ha0 := primitivePrefixAmplitude_nonneg vonMangoldtIntegerCoeff t χ.conductor
    (conductorPrimitiveCharacter χ)
  have hamp' : primitivePrefixAmplitude vonMangoldtIntegerCoeff t χ.conductor
      (conductorPrimitiveCharacter χ) ≤ K₀ * B := by
    rw [hB]; rw [mul_div_assoc] at hamp; exact hamp
  have hfin : ‖Mf (lamChi χ) t‖ ^ 2 ≤ (2 * (K₀ + 1) * B) ^ 2 := by
    refine hsq.trans ?_
    have := mul_le_mul hamp' hamp' ha0 (by positivity)
    have := mul_le_mul hEB hEB hE0 hB0
    nlinarith
  have := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity : 0 ≤ 2 * (K₀ + 1) * B)
    two_ne_zero).mp hfin
  calc ‖Mf (lamChi χ) t‖ ≤ 2 * (K₀ + 1) * B := this
    _ = 2 * (K₀ + 1) * t / L ^ D := by rw [hB]; ring

end Goldbach1745928.V7.Transfer.MobSW
