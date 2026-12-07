import Goldbach1745928.V7.Spectral.Thm102Exc95OneB

/-!
# Lichtman Theorem 9.5 for `N ≥ 1/2`: the `T` bound of (9.19)

spec2's `T_levels` needs `⌊N⌋ ≥ 1`.  For `1/2 ≤ N < 1` the only pair is `m = n = 1`, and the
trivial bound `|S(1,1;k)| ≤ k` gives `∑_q ‖KS_q(1,1; w(·Y))‖ ≪_ε Y^{1+ε}`, which is
`≪ (NY)^ε (NY + N²)`.  `e1_T_levels` combines both cases.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

lemma e1_norm_kloosterman_le (m n : ℤ) (k : ℕ) : ‖kloosterman m n k‖ ≤ k := by
  unfold kloosterman
  refine (norm_sum_le _ _).trans ?_
  simp only [Kl.norm_eAdd, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range k).le

lemma e1_Ak_point_le {w : ℝ → ℂ} {D0 : ℝ} (hD0 : ∀ x, ‖w x‖ ≤ D0) (Y : ℝ) {k : ℕ}
    (hk : 1 ≤ k) : ‖(((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Ak w Y 0 1 k‖ ≤ D0 := by
  have hI : Ioc 0 1 = ({1} : Finset ℕ) := by decide
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold Ak
  rw [hI, Finset.sum_singleton, Finset.sum_singleton, norm_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 := e1_norm_kloosterman_le ((1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) k
  have h2 := hD0 (4 * Real.pi * Y / k * Real.sqrt (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)))
  have h0 : 0 ≤ D0 := (norm_nonneg _).trans (hD0 0)
  calc 1 / (k : ℝ) * (‖kloosterman ((1 : ℕ) : ℤ) ((1 : ℕ) : ℤ) k‖ *
        ‖w (4 * Real.pi * Y / k * Real.sqrt (((1 : ℕ) : ℝ) * ((1 : ℕ) : ℝ)))‖)
      ≤ 1 / (k : ℝ) * (k * D0) := by gcongr
    _ = D0 := by field_simp

/-- The single-point `T` bound: `∑_{q∈L} ‖KS_q(1,1; w(·Y))‖ ≤ C Y^{1+ε}`. -/
theorem e1_T_point {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Finset ℕ) (Y : ℝ), 1 ≤ Y →
      ∑ q ∈ L, ‖∑ m ∈ Ioc (0 : ℕ) 1, ∑ n ∈ Ioc (0 : ℕ) 1,
          kloostermanSide q 1 1 (m : ℤ) (n : ℤ) (fun x => w (x * Y))‖ ≤
        C * Y ^ ε * Y := by
  intro ε hε
  have hws : HasCompactSupport w :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  obtain ⟨D0, hD00, hD0⟩ := iteratedDeriv_bdd hw hws 0
  simp only [iteratedDeriv_zero] at hD0
  obtain ⟨Kτ, hKτ, hτ⟩ := Kl.tau_bound hε
  refine ⟨4 * Real.pi * (Kτ * (4 * Real.pi) ^ ε * D0), by positivity, fun L Y hY => ?_⟩
  have hY0 : 0 < Y := by linarith
  set K0 := ⌊4 * Real.pi * Y * ((1 : ℕ) : ℝ)⌋₊
  have hK0 : 4 * Real.pi * Y * ((1 : ℕ) : ℝ) < K0 + 1 := Nat.lt_floor_add_one _
  have hK0le : (K0 : ℝ) ≤ 4 * Real.pi * Y :=
    (Nat.floor_le (show 0 ≤ 4 * Real.pi * Y * ((1 : ℕ) : ℝ) by positivity)).trans
      (le_of_eq (by push_cast; ring))
  rw [Finset.sum_congr rfl fun q _ => by rw [inner_eq hsupp hY0 q 0 1 K0 hK0]]
  refine (levels_sum_le L _ K0).trans ?_
  have hstep : ∀ k ∈ Icc 1 K0, (k.divisors.card : ℝ) *
      ‖(((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Ak w Y 0 1 k‖ ≤ Kτ * (4 * Real.pi * Y) ^ ε * D0 := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkK : (k : ℝ) ≤ 4 * Real.pi * Y := (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans hK0le
    have ht : (k.divisors.card : ℝ) ≤ Kτ * (4 * Real.pi * Y) ^ ε :=
      (hτ k).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hkK hε.le) hKτ.le)
    exact mul_le_mul ht (e1_Ak_point_le hD0 Y hk1) (norm_nonneg _) (by positivity)
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
  rw [Real.mul_rpow (by positivity) hY0.le]
  calc (K0 : ℝ) * (Kτ * ((4 * Real.pi) ^ ε * Y ^ ε) * D0)
      ≤ (4 * Real.pi * Y) * (Kτ * ((4 * Real.pi) ^ ε * Y ^ ε) * D0) := by gcongr
    _ = _ := by ring

end Goldbach1745928.V7.Spectral
