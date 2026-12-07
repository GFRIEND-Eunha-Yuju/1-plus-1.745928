import Goldbach1745928.V7.Lichtman.DispersionL46Final

/-!
# Lichtman Lemma 4.6 + Lemma 5.1: `E3Bound` from the general Lemma 5.1

`e3Bound_of_lemma51O_proved : LichtmanLemma51O → E3Bound`. Steps (files `DispersionL46*.lean`):
Bezout (`e3_phase`), decomposition into the general outer sum (`dispE3N_eq`),
Fouvry cells (`dispE3_eq_sum_cells`, `x^{ε/100}` cells by goldbach-lean),
2D Abel summation removing `ψ̂₀(hM/P)e(ah/(Pn₁))` (`outer_weight_bound`), and
Lemma 5.1 at `ε' = 9ε/10`. Degenerate cases: vanishing coefficients, and `S < 1` (then `H₂ < 1`).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real Filter
open LiLiuPrereqFouvry.CoprimePartition

noncomputable section

open scoped Classical

theorem rpow_le_of_exp {x a b : ℝ} (hx : 1 ≤ x) (h : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem hH46 {ε x M Q E F S R : ℝ} (hx0 : 0 < x) (hQ : 0 < Q) (hM : 0 < M) (_hE : 0 < E)
    (_hF : 0 < F) (hEF : E * F ≤ x ^ (ε / 1000)) (h128 : (128 : ℝ) ≤ x ^ (7 * ε / 1000)) :
    dispH2 ε x M Q E F S R ≤ x ^ (9 * ε / 10 / 100) * Q * R ^ 2 * S ^ 2 / M := by
  have e1 : x ^ (9 * ε / 10 / 100) = x ^ (7 * ε / 1000) * (x ^ (ε / 1000) * x ^ (ε / 1000)) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; ring_nf
  rw [e1]
  unfold dispH2
  have hxe : 0 < x ^ (ε / 1000) := Real.rpow_pos_of_pos hx0 _
  have hP : 0 ≤ Q * R ^ 2 * S ^ 2 / M := by positivity
  have k1 : 128 * x ^ (ε / 1000) * Q * E * F * (S * R) ^ 2 / M =
      (128 * x ^ (ε / 1000) * (E * F)) * (Q * R ^ 2 * S ^ 2 / M) := by ring
  have k2 : x ^ (7 * ε / 1000) * (x ^ (ε / 1000) * x ^ (ε / 1000)) * Q * R ^ 2 * S ^ 2 / M =
      (x ^ (7 * ε / 1000) * (x ^ (ε / 1000) * x ^ (ε / 1000))) * (Q * R ^ 2 * S ^ 2 / M) := by
    ring
  rw [k1, k2]
  refine mul_le_mul_of_nonneg_right ?_ hP
  have a1 : 128 * x ^ (ε / 1000) * (E * F) ≤ 128 * x ^ (ε / 1000) * x ^ (ε / 1000) :=
    mul_le_mul_of_nonneg_left hEF (by positivity)
  have a2 : 128 * x ^ (ε / 1000) * x ^ (ε / 1000) ≤
      x ^ (7 * ε / 1000) * (x ^ (ε / 1000) * x ^ (ε / 1000)) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h128 hxe.le) hxe.le
  exact a1.trans a2

theorem hT846 {ε x N R S : ℝ} (hx0 : 0 < x) (hN : 1 ≤ N) (hR : 1 / 2 ≤ R) (hS : 0 < S)
    (h51 : N ^ 2 * R ^ 2 * S < x ^ (1 - 15 * ε / 2)) (h16 : (16 : ℝ) ≤ x ^ (15 * ε / 2)) :
    8 * N * R * S ≤ x := by
  have hR0 : 0 < R := by linarith
  have hNR : 1 / 2 ≤ N * R := by nlinarith
  have h1 : 8 * N * R * S ≤ 16 * (N ^ 2 * R ^ 2 * S) := by
    have : 0 ≤ N * R * S := by positivity
    nlinarith
  have h2 : x ^ (1 - 15 * ε / 2) * x ^ (15 * ε / 2) = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have h4 : 0 < x ^ (1 - 15 * ε / 2) := Real.rpow_pos_of_pos hx0 _
  calc 8 * N * R * S ≤ 16 * (N ^ 2 * R ^ 2 * S) := h1
    _ ≤ 16 * x ^ (1 - 15 * ε / 2) := by linarith
    _ ≤ x ^ (15 * ε / 2) * x ^ (1 - 15 * ε / 2) := mul_le_mul_of_nonneg_right h16 h4.le
    _ = x := by rw [mul_comm]; exact h2

set_option maxHeartbeats 1000000 in
theorem e3Bound_of_lemma51O_proved (h51 : LichtmanLemma51O) : E3Bound := by
  obtain ⟨ε₁, hε₁, H51⟩ := h51
  refine ⟨min ε₁ 1, lt_min hε₁ one_pos, ?_⟩
  intro ε hε hεlt c₀ hc₀ Cl
  have hεε₁ : ε < ε₁ := lt_of_lt_of_le hεlt (min_le_left _ _)
  obtain ⟨K₁, X₁, HK⟩ := H51 (9 * ε / 10) (by positivity) (by linarith) c₀ hc₀ Cl
  have ev1 := LiLiuPrereqFouvry.CoprimePartition.eventually_card_realPartition_le_rpow_of_factor
    (C := 2) (by norm_num) (show (0 : ℝ) < ε / 100 by positivity)
  have ev2 := eventually_loglog_cube_le
  have ev3 : ∀ᶠ x : ℝ in atTop, 128 * c₀ < x ^ (17 * ε / 2 - ε / 500) :=
    (tendsto_rpow_atTop (by linarith)).eventually_gt_atTop _
  have ev4 : ∀ᶠ x : ℝ in atTop, (16 : ℝ) ≤ x ^ (15 * ε / 2) :=
    (tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _
  have ev5 : ∀ᶠ x : ℝ in atTop, (128 : ℝ) ≤ x ^ (7 * ε / 1000) :=
    (tendsto_rpow_atTop (by positivity)).eventually_ge_atTop _
  have ev6 : ∀ᶠ x : ℝ in atTop, max X₁ (Real.exp 1 + 1) ≤ x := eventually_ge_atTop _
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp
    (ev1.and (ev2.and (ev3.and (ev4.and (ev5.and ev6)))))
  refine ⟨6 * |K₁| * C46 c₀, X₀, ?_⟩
  intro x hx N M Q E F S R a hsc α β γ c c' hcf e he f hf
  obtain ⟨hcells, hll, hbig, h16, h128, hxX⟩ := hX₀ x hx
  have hxX₁ : X₁ ≤ x := le_trans (le_max_left _ _) hxX
  have hexp : Real.exp 1 < x := by linarith [le_max_right X₁ (Real.exp 1 + 1)]
  have hx1 : 1 ≤ x := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hx0 : 0 < x := by linarith
  have hQ0 : 0 < Q := by linarith [hsc.hQ]
  have hN0 : 0 < N := by linarith [hsc.hN]
  have hM0 : 0 < M := by linarith [hsc.hM]
  have hE0 : 0 < E := by linarith [hsc.hE]
  have hF0 : 0 < F := by linarith [hsc.hF]
  have hS0 : 0 < S := by linarith [hsc.hS]
  have hR0 : 0 < R := by linarith [hsc.hR]
  have hK0 : 0 ≤ 6 * |K₁| * C46 c₀ := by unfold C46; positivity
  have hRHS0 : 0 ≤ 6 * |K₁| * C46 c₀ * N ^ 2 / (Q * x ^ (ε / 4)) := by positivity
  set H := dispH2 ε x M Q E F S R with hHdef
  -- vanishing coefficients
  by_cases hce : (∃ s, c e s ≠ 0) ∧ (∃ r, c' f r ≠ 0)
  swap
  · rw [dispE3_eq_zero_of_coef]
    · simpa using hRHS0
    · intro s₁ r₁ s₂ r₂
      rcases not_and_or.mp hce with h | h
      · push Not at h; simp [h s₁]
      · push Not at h; simp [h r₁]
  obtain ⟨⟨s₀, hs₀⟩, r₀, hr₀⟩ := hce
  have hea : e.Coprime a.natAbs :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_right e s₀) (hcf.hcs e s₀ hs₀).2
  have hfa : f.Coprime a.natAbs :=
    Nat.Coprime.coprime_dvd_left (dvd_mul_right f r₀) (hcf.hc'r f r₀ hr₀).2
  have hda : (e * f).Coprime a.natAbs := Nat.Coprime.mul_left hea hfa
  -- `S < 1`: `H < 1`
  by_cases hS1 : S < 1
  · rw [dispE3_eq_zero_of_H _ _ _ _ _ _ _ _ _ _ _ _ _ _ (dispH2_lt_one hsc hx1 hS1 hbig hε)]
    simpa using hRHS0
  push Not at hS1
  have me := (mem_dyadic hE0.le).mp he
  have mf := (mem_dyadic hF0.le).mp hf
  have he0 : 0 < e := by exact_mod_cast hE0.trans me.1
  have hf0 : 0 < f := by exact_mod_cast hF0.trans mf.1
  -- scale facts
  have hT8 : 8 * N * R * S ≤ x := hT846 hx0 hsc.hN hsc.hR hS0 hsc.h51a h16
  have hT2 : (2 : ℝ) ≤ 8 * N * R * S := by
    have h1 : 1 / 2 ≤ N * R := by nlinarith [hsc.hN, hsc.hR]
    have h2 : 1 / 2 ≤ N * R * S := by nlinarith
    linarith
  set ω := ⌊Real.log (Real.log x) ^ 3⌋₊ with hω
  have hll0 : 0 ≤ Real.log (Real.log x) := by
    apply Real.log_nonneg
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hexp.le
  have hωb : (ω : ℝ) ≤ 2 * Real.log x ^ (1 / 5 : ℝ) :=
    (Nat.floor_le (by positivity)).trans hll
  have hcard := hcells (8 * N * R * S) hT2 hT8 ω hωb
  simp only [LiLiuPrereqFouvry.CoprimePartition.realPartition] at hcard
  -- decomposition into cells
  rw [dispE3_eq_sum_cells α c c' a e f N M Q S R H Cl x ⌊8 * N * R * S⌋₊ ω
      (fun q s₁ r₁ s₂ r₂ n₁ n₂ hs₂ hr₂ hn₁ hn₂ hz hcop =>
        admissible46 hexp hcf hsc.hN hsc.hR hsc.hS hT8 q s₁ r₁ s₂ r₂ n₁ n₂ hs₂ hr₂ hn₁ hn₂ hz
          hcop),
    sum_colors_eq_sum_partition ⌊8 * N * R * S⌋₊ ω
      (fun C => dispE3N α c c' a e f N M Q S R H Cl x ↑C)]
  -- Lemma 5.1 hypotheses at `ε' = 9ε/10`
  have hpow : ∀ {u v : ℝ}, u ≤ v → x ^ u ≤ x ^ v := fun h => rpow_le_of_exp hx1 h
  have hQN' : Q < N / x ^ (9 * ε / 10) :=
    hsc.hQN.trans_le (div_le_div_of_nonneg_left hN0.le (by positivity) (hpow (by linarith)))
  have hH' : H ≤ x ^ (9 * ε / 10 / 100) * Q * R ^ 2 * S ^ 2 / M :=
    hH46 hx0 hQ0 hM0 hE0 hF0 hsc.hEF h128
  have h51a' : N ^ 2 * R ^ 2 * S < x ^ (1 - 7 * (9 * ε / 10)) :=
    hsc.h51a.trans_le (hpow (by linarith))
  have ha' : |(a : ℝ)| < x ^ (1 + 9 * ε / 10) := hsc.ha.trans_le (hpow (by linarith))
  have h51b' : |(a : ℝ)| ^ lichtmanTheta * N * R ^ 2 * S ^ 5 * Q < x ^ (2 - 14 * (9 * ε / 10)) :=
    hsc.h51b.trans_le (hpow (by linarith))
  have h51c' : (N * R / S) ^ (2 * lichtmanTheta) * N * R ^ 2 * S ^ 5 * Q <
      x ^ (2 - 14 * (9 * ε / 10)) := hsc.h51c.trans_le (hpow (by linarith))
  -- one cell
  set T := (⌊H⌋₊ : ℝ) * gam46 a N M Q E F S R / S with hTdef
  have hcellb : ∀ C ∈ partition ⌊8 * N * R * S⌋₊ ω,
      ‖dispE3N α c c' a e f N M Q S R H Cl x ↑C‖ ≤
        2 * (|K₁| * N ^ 2 / (Q * x ^ (9 * ε / 10)) *
          (3 * (12 * π ^ 2 * T ^ 2 + 14 * π * T + 1))) := by
    intro C hC
    have hCC : CrossCoprime (↑C : Set (ℕ × ℕ)) := fun p hp p' hp' =>
      ⟨partition_cross_coprime hC (Finset.mem_coe.mp hp) (Finset.mem_coe.mp hp'),
        partition_cross_coprime hC (Finset.mem_coe.mp hp') (Finset.mem_coe.mp hp)⟩
    refine cell_bound (↑C) hsc.hN hsc.hM hsc.hQ hsc.hE hsc.hF hsc.hS hsc.hR he hf
      hcf.hα hcf.hc hcf.hc' ?_
    intro w l η hw hs hl hη
    refine (HK x hxX₁ N M Q (2 * Q) R S H (4 * R * S) hsc.hN hsc.hM hsc.hQ hsc.hR hS1
      hsc.hx₁ hsc.hx₂ hQN' le_rfl hH' h51a' a hsc.ha₀ ha' h51b' h51c' (e * f)
      (Nat.mul_pos he0 hf0) hda ↑C hCC w l η hw hs hl hη).trans ?_
    gcongr
    exact le_abs_self _
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ hcellb).trans ?_
  rw [nsmul_eq_mul]
  have hT0 : 0 ≤ T := by simp only [hTdef]; unfold gam46; positivity
  have hTb : T ≤ 128 * x ^ (ε / 1000) * (c₀ * x ^ (ε / 4) + 3) :=
    T46_le hx0 hN0 hM0 hQ0 hE0 hF0 hS0 hR0 hsc.hx₁ hsc.ha
  exact final46 hx1 hε hc₀ hT0 hTb (Nat.cast_nonneg _) hcard hQ0

end

end Goldbach1745928.V7.Lichtman
