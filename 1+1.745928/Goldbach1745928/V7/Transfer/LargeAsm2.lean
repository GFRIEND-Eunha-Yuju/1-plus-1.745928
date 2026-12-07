import Goldbach1745928.V7.Transfer.LargeAsm1
import Goldbach1745928.V7.Transfer.DistSmallAsym

/-!
# V7 §3.8: size of the prime-power errors for large-slot boxes

* `sqrt_mul_le_geom`: `√u · t ≤ 4 N^{5/6}` if `t u ≤ 4N`, `u ≥ N^{1/3}`.
* `pp_err_le`: the error of `wErr_theta_lam` is `≤ N^{99/100}`.
* `eventually_large_facts`, `large_absorb`: the eventual size facts and final absorption.
-/

open Filter

namespace Goldbach1745928.V7.Transfer

theorem sqrt_mul_le_geom {N t u : ℕ} (hN : 1 ≤ N) (hu : (N : ℝ) ^ (1 / 3 : ℝ) ≤ u)
    (htu : (t : ℝ) * u ≤ 4 * N) : (Nat.sqrt u : ℝ) * t ≤ 4 * (N : ℝ) ^ (5 / 6 : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h13 : 0 < (N : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hs : ((Nat.sqrt u : ℕ) : ℝ) ^ 2 ≤ u := by exact_mod_cast Nat.sqrt_le' u
  have hsplit : (N : ℝ) = (N : ℝ) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hN0]; norm_num
  have ht : (t : ℝ) ≤ 4 * (N : ℝ) ^ (2 / 3 : ℝ) := by
    have : (t : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) ≤ (4 * (N : ℝ) ^ (2 / 3 : ℝ)) * (N : ℝ) ^ (1 / 3 : ℝ) := by
      calc (t : ℝ) * (N : ℝ) ^ (1 / 3 : ℝ) ≤ t * u :=
            mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
        _ ≤ 4 * N := htu
        _ = _ := by rw [mul_assoc, ← hsplit]
    exact le_of_mul_le_mul_right this h13
  have h53 : (N : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ) = ((N : ℝ) ^ (5 / 6 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    conv_lhs => arg 1; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN0]; norm_num
  have hsq : ((Nat.sqrt u : ℝ) * t) ^ 2 ≤ (4 * (N : ℝ) ^ (5 / 6 : ℝ)) ^ 2 := by
    calc ((Nat.sqrt u : ℝ) * t) ^ 2 = ((Nat.sqrt u : ℕ) : ℝ) ^ 2 * (t : ℝ) ^ 2 := by ring
      _ ≤ (u : ℝ) * (t : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hs (by positivity)
      _ = ((t : ℝ) * u) * t := by ring
      _ ≤ (4 * (N : ℝ)) * (4 * (N : ℝ) ^ (2 / 3 : ℝ)) :=
          mul_le_mul htu ht (Nat.cast_nonneg _) (by positivity)
      _ = 16 * ((N : ℝ) * (N : ℝ) ^ (2 / 3 : ℝ)) := by ring
      _ = _ := by rw [h53]; ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp hsq

theorem pp_err_le {N t : ℕ} {Cc L Tc : ℝ} (e : ℕ) (hN2 : 2 ≤ Real.log N) (hCc : 0 ≤ Cc)
    (ht : t ≤ N) (hL0 : 0 ≤ L) (hL : L ≤ Real.log N) (hTc : 0 ≤ Tc)
    (hs : (Nat.sqrt t : ℝ) * Tc ≤ 4 * (N : ℝ) ^ (5 / 6 : ℝ))
    (hK : 144 * Cc ^ 2 * 3 ^ e * Real.log N ^ (5 + e) ≤ (N : ℝ) ^ (1 / 6 - 1 / 50 : ℝ)) :
    Cc * (Real.log t * L) * Real.sqrt (((Nat.sqrt t * Nat.log 2 t : ℝ) * Tc) *
      (12 * N * (1 + Real.log (2 * N)) ^ e)) ≤ (N : ℝ) ^ (99 / 100 : ℝ) := by
  have hN0' : N ≠ 0 := by rintro rfl; simp at hN2; linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0'
  have hlN : 0 ≤ Real.log N := by linarith
  have hlt0 : 0 ≤ Real.log t := Real.log_natCast_nonneg t
  have hlt : Real.log t ≤ Real.log N := by
    rcases Nat.eq_zero_or_pos t with h0 | h0
    · subst h0; simpa using hlN
    · exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast ht)
  have hℓ : (Nat.log 2 t : ℝ) ≤ 3 * Real.log N := by
    have h1 : (Nat.log 2 t : ℝ) ≤ ((Nat.log 2 N + 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.log_mono_right ht).trans (by omega)
    exact h1.trans (natLog_add_two_le hN2)
  have hW : 1 + Real.log (2 * N) ≤ 3 * Real.log N := by
    rw [Real.log_mul (by norm_num) hN0.ne']
    linarith [Real.log_two_lt_d9]
  have hW0 : 0 ≤ 1 + Real.log (2 * N) := by
    rw [Real.log_mul (by norm_num) hN0.ne']; linarith [Real.log_two_gt_d9]
  set a := Cc * (Real.log t * L) with ha
  set b := ((Nat.sqrt t * Nat.log 2 t : ℝ) * Tc) * (12 * N * (1 + Real.log (2 * N)) ^ e) with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  set X := (N : ℝ) ^ (99 / 100 : ℝ) with hX
  have hX2 : (N : ℝ) ^ (1 / 6 - 1 / 50 : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) * N = X ^ 2 := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le, ← Real.rpow_add hN0]
    conv_lhs => arg 2; rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN0]; norm_num
  have hab : a ^ 2 * b ≤ X ^ 2 := by
    have h1 : a ^ 2 ≤ Cc ^ 2 * Real.log N ^ 4 := by
      rw [ha, mul_pow]
      gcongr
      calc (Real.log t * L) ^ 2 ≤ (Real.log N * Real.log N) ^ 2 := by gcongr
        _ = _ := by ring
    have h2 : b ≤ (4 * (N : ℝ) ^ (5 / 6 : ℝ) * (3 * Real.log N)) *
        (12 * N * (3 * Real.log N) ^ e) := by
      rw [hb]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · calc (Nat.sqrt t * Nat.log 2 t : ℝ) * Tc = ((Nat.sqrt t : ℝ) * Tc) * Nat.log 2 t := by
              ring
          _ ≤ _ := mul_le_mul hs hℓ (by positivity) (by positivity)
      · gcongr
    calc a ^ 2 * b ≤ (Cc ^ 2 * Real.log N ^ 4) * ((4 * (N : ℝ) ^ (5 / 6 : ℝ) *
          (3 * Real.log N)) * (12 * N * (3 * Real.log N) ^ e)) :=
          mul_le_mul h1 h2 hb0 (by positivity)
      _ = (144 * Cc ^ 2 * 3 ^ e * Real.log N ^ (5 + e)) * (N : ℝ) ^ (5 / 6 : ℝ) * N := by
          ring
      _ ≤ (N : ℝ) ^ (1 / 6 - 1 / 50 : ℝ) * (N : ℝ) ^ (5 / 6 : ℝ) * N := by gcongr
      _ = X ^ 2 := hX2
  calc a * Real.sqrt b = Real.sqrt (a ^ 2 * b) := by
        rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha0]
    _ ≤ Real.sqrt (X ^ 2) := Real.sqrt_le_sqrt hab
    _ = X := Real.sqrt_sq (by positivity)

theorem eventually_large_facts (A Cc : ℝ) (e : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ 2 ≤ Real.log N ∧ 3 ≤ (N : ℝ) ^ (1 / 3 : ℝ) ∧
      Lichtman.z0 N < (N : ℝ) ^ (1 / 3 : ℝ) ∧
      144 * Cc ^ 2 * 3 ^ e * Real.log N ^ (5 + e) ≤ (N : ℝ) ^ (1 / 6 - 1 / 50 : ℝ) ∧
      4 * Real.log N ^ A ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h3 := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop 2, h3.eventually_ge_atTop 3,
    ev_z0_lt (by norm_num : (0 : ℝ) < 1 / 3),
    ev_logpow_le' (by norm_num : (0 : ℝ) < 1 / 6 - 1 / 50) ((5 + e : ℕ) : ℝ)
      (144 * Cc ^ 2 * 3 ^ e),
    ev_logpow_le' (by norm_num : (0 : ℝ) < 1 / 100) A 4] with N hN2 hL h3' hz hK hA
  simp only [Function.comp] at hL h3'
  refine ⟨hN2, hL, h3', ?_, by rwa [Real.rpow_natCast] at hK, hA⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have := hz N (by
    calc (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = N := Real.rpow_one _) le_rfl
  linarith

theorem large_absorb {N A E0 R : ℝ} (hN : 0 < N) (hlog : 2 ≤ Real.log N)
    (h4 : 4 * Real.log N ^ A ≤ N ^ (1 / 100 : ℝ))
    (hE0 : E0 ≤ N / Real.log N ^ (|A| + 1)) (hR : R ≤ N ^ (99 / 100 : ℝ)) :
    E0 + 2 * R ≤ N / Real.log N ^ A := by
  have hl0 : 0 < Real.log N := by linarith
  have hLA : 0 < Real.log N ^ A := Real.rpow_pos_of_pos hl0 _
  have h1 : N / Real.log N ^ (|A| + 1) ≤ N / Real.log N ^ A / 2 := by
    rw [Real.rpow_add hl0, Real.rpow_one, div_div]
    refine div_le_div_of_nonneg_left hN.le (by positivity) ?_
    have : Real.log N ^ A ≤ Real.log N ^ |A| :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_abs_self A)
    nlinarith
  have h2 : (N : ℝ) ^ (99 / 100 : ℝ) ≤ N / Real.log N ^ A / 4 := by
    rw [div_div, le_div_iff₀ (by positivity)]
    calc N ^ (99 / 100 : ℝ) * (Real.log N ^ A * 4) = (4 * Real.log N ^ A) * N ^ (99 / 100 : ℝ) := by
          ring
      _ ≤ N ^ (1 / 100 : ℝ) * N ^ (99 / 100 : ℝ) := by gcongr
      _ = N := by rw [← Real.rpow_add hN]; norm_num
  linarith

end Goldbach1745928.V7.Transfer
