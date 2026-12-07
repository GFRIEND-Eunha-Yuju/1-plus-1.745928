import Mathlib

/-!
# Exceptional spectrum: dyadic summation of large-sieve bounds (owner: spec2)

If `∑_{κ_j ≤ K} u_j ≤ L (K² + V)` for all `K ≥ 1` and the weights satisfy `v_j ≤ A₀`
(`κ_j ≤ 1`), `v_j ≤ A κ_j^{-5/2}` (`κ_j ≥ 1`), then `∑ u_j v_j ≤ (A₀ + 16A) L (1 + V)`.
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral

lemma rpow_neg_five_halves {x : ℝ} (hx : 0 < x) :
    x ^ (-(5 / 2 : ℝ)) = 1 / (x ^ 2 * Real.sqrt x) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hx, Real.rpow_neg hx.le]
  norm_num

lemma geom_sqrt_two (K : ℕ) : ∑ k ∈ range K, ((Real.sqrt 2)⁻¹) ^ k ≤ 4 := by
  have h2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hρ0 : 0 ≤ (Real.sqrt 2)⁻¹ := by positivity
  have hρ1 : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  have hlt : (Real.sqrt 2)⁻¹ < 1 := by linarith
  have := geom_sum_Ico_le_of_lt_one (m := 0) (n := K) hρ0 hlt
  rw [Finset.range_eq_Ico]
  refine this.trans ?_
  rw [div_le_iff₀ (by linarith)]; nlinarith

theorem dyadic_combine {ι : Type*} (G : Finset ι) (κ u v : ι → ℝ)
    (hu : ∀ j ∈ G, 0 ≤ u j) {A0 A Lc V : ℝ} (hA0 : 0 ≤ A0) (hA : 0 ≤ A) (hLc : 0 ≤ Lc)
    (hV : 0 ≤ V)
    (hv1 : ∀ j ∈ G, κ j ≤ 1 → v j ≤ A0)
    (hv2 : ∀ j ∈ G, 1 ≤ κ j → v j ≤ A / (κ j ^ 2 * Real.sqrt (κ j)))
    (hLS : ∀ K : ℝ, 1 ≤ K → ∑ j ∈ G.filter (fun j => κ j ≤ K), u j ≤ Lc * (K ^ 2 + V)) :
    ∑ j ∈ G, u j * v j ≤ (A0 + 16 * A) * Lc * (1 + V) := by
  set ρ : ℝ := (Real.sqrt 2)⁻¹ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  -- a bound for all `κ_j`
  obtain ⟨Kmax, hKmax⟩ : ∃ Kmax : ℕ, ∀ j ∈ G, κ j < 2 ^ Kmax := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ j ∈ G, |κ j|) (by norm_num : (1 : ℝ) < 2)
    refine ⟨n, fun j hj => lt_of_le_of_lt ((le_abs_self _).trans ?_) hn⟩
    exact Finset.single_le_sum (f := fun j => |κ j|) (fun i _ => abs_nonneg _) hj
  set a : ℕ → ℝ := fun k => A / (4 ^ k * Real.sqrt 2 ^ k) with ha
  have ha0 : ∀ k, 0 ≤ a k := fun k => by positivity
  -- pointwise domination
  have hpt : ∀ j ∈ G, u j * v j ≤
      A0 * (if κ j ≤ 1 then u j else 0) +
        ∑ k ∈ range Kmax, a k * (if κ j ≤ 2 ^ (k + 1) then u j else 0) := by
    intro j hj
    have hsum0 : 0 ≤ ∑ k ∈ range Kmax, a k * (if κ j ≤ 2 ^ (k + 1) then u j else 0) :=
      Finset.sum_nonneg fun k _ => mul_nonneg (ha0 k) (by split_ifs <;> linarith [hu j hj])
    by_cases h1 : κ j ≤ 1
    · rw [if_pos h1]
      nlinarith [hv1 j hj h1, hu j hj]
    · push Not at h1
      obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near h1.le (by norm_num : (1 : ℝ) < 2)
      have hkK : k < Kmax := by
        have := lt_of_le_of_lt hk1 (hKmax j hj)
        exact (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp this
      have hvk : v j ≤ a k := by
        refine (hv2 j hj h1.le).trans ?_
        rw [ha]
        apply div_le_div_of_nonneg_left hA (by positivity)
        have h4 : (4 : ℝ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [h4]
        have hs : Real.sqrt 2 ^ k = Real.sqrt (2 ^ k) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
            ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num), mul_comm]
        rw [hs]
        have h2k : (0 : ℝ) ≤ 2 ^ k := by positivity
        exact mul_le_mul (pow_le_pow_left₀ h2k hk1 2) (Real.sqrt_le_sqrt hk1)
          (Real.sqrt_nonneg _) (by positivity)
      rw [if_neg (not_le.mpr h1), mul_zero, zero_add]
      have hterm : a k * (if κ j ≤ 2 ^ (k + 1) then u j else 0) ≤
          ∑ k ∈ range Kmax, a k * (if κ j ≤ 2 ^ (k + 1) then u j else 0) :=
        Finset.single_le_sum (f := fun k => a k * (if κ j ≤ 2 ^ (k + 1) then u j else 0))
          (fun i _ => mul_nonneg (ha0 i) (by split_ifs <;> linarith [hu j hj]))
          (Finset.mem_range.mpr hkK)
      rw [if_pos hk2.le] at hterm
      nlinarith [hu j hj]
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum, ← Finset.sum_filter]
  have h1 := hLS 1 le_rfl
  have hk : ∀ k ∈ range Kmax, a k * ∑ j ∈ G.filter (fun j => κ j ≤ 2 ^ (k + 1)), u j ≤
      A * (4 + V) * Lc * ρ ^ k := by
    intro k _
    have hLSk := hLS (2 ^ (k + 1)) (one_le_pow₀ (by norm_num))
    refine (mul_le_mul_of_nonneg_left hLSk (ha0 k)).trans ?_
    rw [ha]
    have hpos : (0 : ℝ) < 4 ^ k * Real.sqrt 2 ^ k := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    have hρk : ρ ^ k * Real.sqrt 2 ^ k = 1 := by
      rw [← mul_pow, hρ, inv_mul_cancel₀ (by positivity), one_pow]
    have h4 : ((2 : ℝ) ^ (k + 1)) ^ 2 = 4 * 4 ^ k := by
      rw [← pow_mul, show (k + 1) * 2 = 2 * k + 2 by ring, pow_add, pow_mul]; norm_num; ring
    rw [h4]
    have h4k : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
    calc A * (Lc * (4 * 4 ^ k + V)) ≤ A * (Lc * (4 * 4 ^ k + V * 4 ^ k)) := by
          gcongr; nlinarith
      _ = A * (4 + V) * (ρ ^ k * Real.sqrt 2 ^ k) * 4 ^ k * Lc := by rw [hρk]; ring
      _ = _ := by ring
  have hsumk := Finset.sum_le_sum hk
  rw [← Finset.mul_sum] at hsumk
  have hg := geom_sqrt_two Kmax
  have hAV : 0 ≤ A * (4 + V) * Lc := by positivity
  calc A0 * ∑ j ∈ G.filter (fun j => κ j ≤ 1), u j +
        ∑ k ∈ range Kmax, a k * ∑ j ∈ G.filter (fun j => κ j ≤ 2 ^ (k + 1)), u j
      ≤ A0 * (Lc * (1 ^ 2 + V)) + A * (4 + V) * Lc * 4 := by
        gcongr
        exact hsumk.trans (mul_le_mul_of_nonneg_left hg hAV)
    _ ≤ (A0 + 16 * A) * Lc * (1 + V) := by
        have : A * (4 + V) * Lc * 4 ≤ 16 * A * Lc * (1 + V) := by
          have := mul_nonneg hA hLc
          nlinarith
        nlinarith

end Goldbach1745928.V7.Spectral
