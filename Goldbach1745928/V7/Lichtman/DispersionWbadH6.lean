import Goldbach1745928.V7.Lichtman.DispersionWbadH5

/-!
# `LeafWbad`: the proof (`leafWbad_proved'`), from `wbH_total` and `wbH_alg`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- `ω(X) + ω(n) ≤ 8 log x` when `|X|, n ≤ x²/2`-ish. -/
theorem wbH_omega_le {x : ℝ} (hx : 1 ≤ x) {a : ℤ} {m n : ℕ} (hX : wbX a m n ≠ 0) (hn : 1 ≤ n)
    (hXb : |((wbX a m n : ℤ) : ℝ)| ≤ x ^ 2) (hnb : (n : ℝ) ≤ x ^ 2) :
    ((wbX a m n).natAbs.primeFactors.card : ℝ) + (n.primeFactors.card : ℝ) ≤ 8 * Real.log x := by
  have h1 := wb_card_primeFactors_le (Y := (wbX a m n).natAbs)
    (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hX))
  have h2 := wb_card_primeFactors_le hn
  have hx0 : 0 < x := by linarith
  have hlx : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; norm_num
  have e1 : (((wbX a m n).natAbs : ℕ) : ℝ) = |((wbX a m n : ℤ) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hX1 : (1 : ℝ) ≤ (((wbX a m n).natAbs : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hX)
  have l1 : Real.log (((wbX a m n).natAbs : ℕ) : ℝ) ≤ 2 * Real.log x := by
    rw [← hlx]; apply Real.log_le_log (by linarith); rw [e1]; exact hXb
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have l2 : Real.log (n : ℝ) ≤ 2 * Real.log x := by
    rw [← hlx]; exact Real.log_le_log (by linarith) hnb
  linarith

theorem wbH_scal {x c₀ M N : ℝ} {a : ℤ} (hxpos : 0 < x) (hc₀ : 1 ≤ c₀) (hN1 : 1 ≤ N)
    (hM1 : 1 ≤ M) (_hNM : N * M ≤ c₀ * x) (hxNM : x ≤ c₀ * (N * M))
    (ha54 : |(a : ℝ)| ≤ x ^ (5 / 4 : ℝ)) (h34 : 2 * c₀ ^ 2 ≤ x ^ (3 / 4 : ℝ)) :
    1 ≤ M * N ∧ |(a : ℝ)| ≤ (M * N) ^ 2 ∧ 2 * x ^ (5 / 4 : ℝ) ≤ x ^ 2 := by
  have hx2eq : x ^ (5 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x ^ 2 := by
    rw [← Real.rpow_add hxpos]; norm_num
  have hp54 := Real.rpow_pos_of_pos hxpos (5 / 4 : ℝ)
  have hc2 : 1 ≤ c₀ ^ 2 := one_le_pow₀ hc₀
  have h54 : 2 * c₀ ^ 2 * x ^ (5 / 4 : ℝ) ≤ x ^ 2 := by
    rw [← hx2eq, mul_comm (x ^ (5 / 4 : ℝ))]
    exact mul_le_mul_of_nonneg_right h34 hp54.le
  have h54' : 2 * x ^ (5 / 4 : ℝ) ≤ x ^ 2 := by
    have : 2 * x ^ (5 / 4 : ℝ) ≤ 2 * c₀ ^ 2 * x ^ (5 / 4 : ℝ) := by
      have := mul_le_mul_of_nonneg_right hc2 hp54.le; linarith
    linarith
  have hMN1 : 1 ≤ M * N := by nlinarith
  refine ⟨hMN1, ?_, h54'⟩
  have h1 : x ^ 2 ≤ c₀ ^ 2 * (M * N) ^ 2 := by
    have := pow_le_pow_left₀ hxpos.le hxNM 2
    rw [mul_pow, mul_comm N M] at this; exact this
  have h2 : c₀ ^ 2 * |(a : ℝ)| ≤ c₀ ^ 2 * (M * N) ^ 2 := by
    have : c₀ ^ 2 * |(a : ℝ)| ≤ c₀ ^ 2 * x ^ (5 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left ha54 (by positivity)
    linarith
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem wbH_Omega {x c₀ M N : ℝ} {a : ℤ} (hxge1 : 1 ≤ x) (hc₀ : 1 ≤ c₀) (hN1 : 1 ≤ N)
    (hM1 : 1 ≤ M) (hNM : N * M ≤ c₀ * x) (hx5 : 12 * c₀ ≤ x)
    (ha54 : |(a : ℝ)| ≤ x ^ (5 / 4 : ℝ)) (h54' : 2 * x ^ (5 / 4 : ℝ) ≤ x ^ 2) :
    ∀ m ∈ mRange M, ∀ n ∈ dyadic N, wbX a m n ≠ 0 →
      ((wbX a m n).natAbs.primeFactors.card : ℝ) + (n.primeFactors.card : ℝ) ≤
        8 * Real.log x := by
  intro m hm n hn hX
  have hm3 : (m : ℝ) ≤ 3 * M := by
    unfold mRange at hm
    exact (Nat.le_floor_iff (by linarith)).mp (mem_Icc.mp hm).2
  have hn2 := (mem_dyadic (by linarith)).mp hn
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) < n := by linarith [hn2.1]
    exact_mod_cast this
  have h6 : 6 * (c₀ * x) ≤ x ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right hx5 (show (0 : ℝ) ≤ x by linarith)
    nlinarith
  have hNNM : N ≤ N * M := by
    have := mul_le_mul_of_nonneg_left hM1 (show (0 : ℝ) ≤ N by linarith); linarith
  apply wbH_omega_le hxge1 hX hn1
  · have e : ((wbX a m n : ℤ) : ℝ) = (m : ℝ) * n - a := by unfold wbX; push_cast; ring
    rw [e]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hmn : (m : ℝ) * n ≤ 3 * M * (2 * N) :=
      mul_le_mul hm3 hn2.2 (Nat.cast_nonneg _) (by linarith)
    have hmn0 : (0 : ℝ) ≤ m * n := by positivity
    calc |(m : ℝ) * n - a| ≤ |(m : ℝ) * n| + |(a : ℝ)| := abs_sub _ _
      _ ≤ 6 * (c₀ * x) + x ^ (5 / 4 : ℝ) := by
          rw [abs_of_nonneg hmn0]
          have : 3 * M * (2 * N) = 6 * (N * M) := by ring
          linarith
      _ ≤ x ^ 2 := by linarith
  · linarith [hn2.2]

theorem leafWbad_proved' : LeafWbad := by
  refine ⟨1, one_pos, ?_⟩
  intro ε hε hε1 c₀ hc₀ A hA
  obtain ⟨C₉, K₉, hC₉, hK₉, h9⟩ := sum_card_divisors_mn_sub_pow 9
  set k := K₉ + 2 * A with hk
  have hk0 : 0 ≤ k := by rw [hk]; linarith
  refine ⟨4 * k + 2 * A, fun Cl hCl => ?_⟩
  obtain ⟨X₁, hX₁⟩ := wb_log_pow_le_z0 384 (1 + 4 * k + 2 * A) (by norm_num)
  obtain ⟨X₂, hX₂⟩ := eventually_mul_log_rpow_le_rpow 432 (1 + 4 * k + 2 * A) (999 * ε / 1000)
    (by positivity)
  obtain ⟨X₃, hX₃⟩ := eventually_mul_log_rpow_le_rpow (2 * c₀ ^ 2) 0 (3 / 4) (by norm_num)
  refine ⟨c₀ ^ 2 * (98 + 2 * (C₉ * 2 ^ K₉)),
    max (max X₁ X₂) (max X₃ (max (Real.exp (Real.log c₀ + 1)) (12 * c₀))), by positivity, ?_⟩
  intro x hx N M Q E F S R a sc α β γ c c' hco
  have hx1 : X₁ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X₂ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : X₃ ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4 : Real.exp (Real.log c₀ + 1) ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hx5 : 12 * c₀ ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hx
  have hc0 : (0 : ℝ) < c₀ := by linarith
  have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx4
  set L := Real.log x with hL
  have hLc : Real.log c₀ + 1 ≤ L := by rw [hL, Real.le_log_iff_exp_le hxpos]; exact hx4
  have hlc0 : 0 ≤ Real.log c₀ := Real.log_nonneg hc₀
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hxge1 : 1 ≤ x := by
    have : Real.exp 1 ≤ x := le_trans (Real.exp_le_exp.mpr (by linarith)) hx4
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hQ0 : 0 < Q := by linarith [sc.hQ]
  have hE0 : 0 < E := by linarith [sc.hE]
  have hF0 : 0 < F := by linarith [sc.hF]
  have hN1 := sc.hN
  have hM1 := sc.hM
  set P := Q * E * F with hP
  have hP0 : 0 < P := by positivity
  have ha54 : |(a : ℝ)| ≤ x ^ (5 / 4 : ℝ) :=
    sc.ha.le.trans (Real.rpow_le_rpow_of_exponent_le hxge1 (by linarith))
  have h34 : 2 * c₀ ^ 2 ≤ x ^ (3 / 4 : ℝ) := by
    have := hX₃ x hx3; rwa [Real.rpow_zero, mul_one] at this
  have hNM : N * M ≤ c₀ * x := sc.hx₂
  obtain ⟨hMN1, haMN, h54'⟩ := wbH_scal hxpos hc₀ hN1 hM1 hNM sc.hx₁ ha54 h34
  have hΩ := wbH_Omega hxge1 hc₀ hN1 hM1 hNM hx5 ha54 h54'
  set T := L ^ k with hT
  have hT1 : 1 ≤ T := Real.one_le_rpow hL1 hk0
  have htot := wbH_total hco (N := N) (M := M) (Q := Q) (E := E) (F := F) (S := S) (R := R)
    (Cl := Cl) (T := T) (Ω := 8 * L) (by linarith) (by linarith) sc.hQ sc.hE sc.hF
    (Real.rpow_pos_of_pos hxpos _) (by positivity) hT1 (by positivity) hΩ
  have hTG : T = L ^ K₉ * L ^ (2 * A) := by rw [hT, hk, Real.rpow_add hL0]
  have hG0 : 0 < L ^ (2 * A) := Real.rpow_pos_of_pos hL0 _
  have hS9 : ∑ m ∈ mRange M, ∑ n ∈ dyadic N, wbD a m n ^ 9 ≤
      (C₉ * 2 ^ K₉) * (M * N) * (T / L ^ (2 * A)) := by
    have e : ∑ m ∈ mRange M, ∑ n ∈ dyadic N, wbD a m n ^ 9 =
        ∑ m ∈ Icc 1 ⌊3 * M⌋₊, ∑ n ∈ dyadic N,
          (if ((m * n : ℕ) : ℤ) = a then (0 : ℝ)
            else ((((m * n : ℕ) : ℤ) - a).natAbs.divisors.card : ℝ) ^ 9) := by
      unfold mRange
      refine sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
      unfold wbD wbX
      split_ifs with h
      · rw [h, sub_self]; simp
      · rfl
    rw [e]
    refine (h9 M N a sc.hM sc.hN haMN).trans ?_
    have hl : Real.log (M * N) + 1 ≤ 2 * L := by
      have : Real.log (M * N) ≤ Real.log (c₀ * x) :=
        Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul hc0.ne' hxpos.ne'] at this
      linarith
    have hl0 : 0 ≤ Real.log (M * N) + 1 := by
      have := Real.log_nonneg hMN1; linarith
    have hpow : (Real.log (M * N) + 1) ^ K₉ ≤ 2 ^ K₉ * L ^ K₉ := by
      rw [← Real.mul_rpow (by norm_num) hL0.le]
      exact Real.rpow_le_rpow hl0 hl hK₉
    have hTG' : T / L ^ (2 * A) = L ^ K₉ := by rw [hTG]; field_simp
    rw [hTG']
    have : 0 ≤ C₉ * (M * N) := by positivity
    calc C₉ * (M * N) * (Real.log (M * N) + 1) ^ K₉ ≤ C₉ * (M * N) * (2 ^ K₉ * L ^ K₉) :=
          mul_le_mul_of_nonneg_left hpow this
      _ = _ := by ring
  have hT4 : T ^ 4 = L ^ (4 * k) := by
    rw [hT, ← Real.rpow_mul_natCast hL0.le]; ring_nf
  have hLYG : L * T ^ 4 * L ^ (2 * A) = L ^ (1 + 4 * k + 2 * A) := by
    rw [hT4, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one]
  have h1 : 384 * L * T ^ 4 * L ^ (2 * A) ≤ z0 x := by
    have := hX₁ x hx1; rw [← hLYG] at this; linarith
  have hxe : P * x ^ (999 * ε / 1000) ≤ N := by
    have hQN := sc.hQN
    have hEF := sc.hEF
    have hxe0 := Real.rpow_pos_of_pos hxpos ε
    have hsplit : x ^ (ε / 1000) * x ^ (999 * ε / 1000) = x ^ ε := by
      rw [← Real.rpow_add hxpos]; ring_nf
    have hq : Q * x ^ ε ≤ N := by rw [lt_div_iff₀ hxe0] at hQN; linarith
    have hEF0 : 0 < E * F := by positivity
    calc P * x ^ (999 * ε / 1000) = Q * (E * F) * x ^ (999 * ε / 1000) := by rw [hP]; ring
      _ ≤ Q * x ^ (ε / 1000) * x ^ (999 * ε / 1000) := by gcongr
      _ = Q * x ^ ε := by rw [mul_assoc, hsplit]
      _ ≤ N := hq
  have h2 : 432 * L * T ^ 4 * L ^ (2 * A) * P ≤ N := by
    have := hX₂ x hx2; rw [← hLYG] at this
    have hP' : 0 ≤ P := hP0.le
    calc 432 * L * T ^ 4 * L ^ (2 * A) * P = P * (432 * (L * T ^ 4 * L ^ (2 * A))) := by ring
      _ ≤ P * x ^ (999 * ε / 1000) := mul_le_mul_of_nonneg_left this hP'
      _ ≤ N := hxe
  have h3 : T ^ 4 * L ^ (2 * A) ≤ L ^ Cl := by
    rw [hT4, ← Real.rpow_add hL0]
    exact Real.rpow_le_rpow_of_exponent_le hL1 hCl
  have hPN : P ≤ N := by
    have : 1 ≤ x ^ (999 * ε / 1000) := Real.one_le_rpow hxge1 (by positivity)
    nlinarith
  have halg := wbH_alg (P := P) (M := M) (N := N) (x := x) (L := L) (z := z0 x) (T := T)
    (Y := T ^ 4) (G := L ^ (2 * A)) (LC := L ^ Cl) (c₀ := c₀) hP0 (by linarith) (by linarith)
    hL1 (Real.rpow_pos_of_pos hxpos _) (by linarith) (by positivity) hG0
    (Real.rpow_pos_of_pos hL0 _) (by positivity) h1 h2 h3 hPN hS9 (by linarith) hc₀
  refine htot.trans (le_trans halg (le_of_eq ?_))
  rw [hP]


end

end Goldbach1745928.V7.Lichtman
