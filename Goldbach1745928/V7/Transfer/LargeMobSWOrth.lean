import Goldbach1745928.V7.Transfer.LargeMobSWIdent

/-!
# Orthogonality: the AP discrepancy of `μ` is an average over nonprincipal characters
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach1745928.V7.Transfer.MobSW

theorem Icc_one_eq_Ioc (y : ℕ) : Icc 1 y = Ioc 0 y := by ext; simp; omega

theorem char_expand (q a y : ℕ) [NeZero q] (ha : IsUnit (a : ZMod q)) :
    ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * Mf (muChi χ) y =
      (q.totient : ℂ) * ∑ n ∈ Icc 1 y with n ≡ a [MOD q], (μ n : ℂ) := by
  simp only [Mf, muChi, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_filter, Icc_one_eq_Ioc]
  refine Finset.sum_congr rfl fun n _ => ?_
  have h := DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha (n : ZMod q)
  have h' : ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * ((μ n : ℂ) * χ n) =
      (μ n : ℂ) * ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * χ n := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun χ _ => by ring
  rw [h', h]
  have e : ((a : ZMod q) = (n : ZMod q)) ↔ n ≡ a [MOD q] := by
    rw [ZMod.natCast_eq_natCast_iff]; exact ⟨fun h => h.symm, fun h => h.symm⟩
  by_cases hn : n ≡ a [MOD q]
  · rw [if_pos (e.mpr hn), if_pos hn]; ring
  · rw [if_neg (fun h => hn (e.mp h)), if_neg hn]; ring

theorem principal_term (q a y : ℕ) [NeZero q] (ha : IsUnit (a : ZMod q)) :
    (1 : DirichletCharacter ℂ q) ((a : ZMod q)⁻¹) * Mf (muChi (1 : DirichletCharacter ℂ q)) y =
      ∑ n ∈ Icc 1 y with n.Coprime q, (μ n : ℂ) := by
  rw [MulChar.one_apply ⟨⟨_, _, ZMod.inv_mul_of_unit _ ha, ZMod.mul_inv_of_unit _ ha⟩, rfl⟩, one_mul, Finset.sum_filter, Icc_one_eq_Ioc]
  unfold Mf muChi
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : n.Coprime q
  · rw [if_pos hn, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr hn), mul_one]
  · rw [if_neg hn, MulChar.map_nonunit _ (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h)),
      mul_zero]

/-- The discrepancy is bounded by the largest nonprincipal character sum. -/
theorem orth_bound (q a y : ℕ) (hq : 1 ≤ q) (ha : a.Coprime q) (E : ℝ) (hE : 0 ≤ E)
    (h : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖Mf (muChi χ) y‖ ≤ E) :
    |(∑ n ∈ Icc 1 y with n ≡ a [MOD q], (μ n : ℝ)) -
        (1 / (q.totient : ℝ)) * ∑ n ∈ Icc 1 y with n.Coprime q, (μ n : ℝ)| ≤ E := by
  have : NeZero q := ⟨by omega⟩
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have hφC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have hexp := char_expand q a y hu
  rw [← Finset.add_sum_erase _ _ (mem_univ 1), principal_term q a y hu] at hexp
  set S := ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), χ ((a : ZMod q)⁻¹) * Mf (muChi χ) y
  have key : (((∑ n ∈ Icc 1 y with n ≡ a [MOD q], (μ n : ℝ)) -
      (1 / (q.totient : ℝ)) * ∑ n ∈ Icc 1 y with n.Coprime q, (μ n : ℝ) : ℝ) : ℂ) =
      (1 / (q.totient : ℂ)) * S := by
    push_cast
    rw [← sub_eq_iff_eq_add'.mpr hexp.symm]
    field_simp
  rw [← Real.norm_eq_abs, ← Complex.norm_real, key, norm_mul]
  have hS : ‖S‖ ≤ q.totient * E := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ χ ∈ univ.erase (1 : DirichletCharacter ℂ q),
        ‖χ ((a : ZMod q)⁻¹) * Mf (muChi χ) y‖ ≤ E := by
      intro χ hχ
      rw [norm_mul]
      have := mul_le_mul (χ.norm_le_one ((a : ZMod q)⁻¹)) (h χ (mem_erase.mp hχ).1)
        (norm_nonneg _) zero_le_one
      linarith
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) ≤ q.totient := by
      have h1 := Finset.card_erase_le (s := (univ : Finset (DirichletCharacter ℂ q))) (a := 1)
      have h2 : (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
        rw [card_univ, ← Nat.card_eq_fintype_card,
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
      rw [h2] at h1
      exact_mod_cast h1
    exact mul_le_mul_of_nonneg_right hc hE
  rw [norm_div, norm_one, Complex.norm_natCast]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hφ]
  linarith

end Goldbach1745928.V7.Transfer.MobSW
