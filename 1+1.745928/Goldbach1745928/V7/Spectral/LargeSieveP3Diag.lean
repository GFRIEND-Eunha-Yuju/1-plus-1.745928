import Goldbach1745928.V7.Spectral.LargeSieveP3OffC

/-!
# P3 leaf: diagonal `Csum` bound (spec1)

For `k = 0` and `0 < |β| ≤ √N / 2`, the smoothed sum `Csum c (boxR N 2) etaR 0 β` is
`≪ 1/β²` (non-stationary phase with `A = 2`, gap `δ = |β|/(4√N)`), and trivially `≤ 3N`.
-/

open Finset

namespace Goldbach1745928.V7.Spectral.P3

open NSP Nat

lemma sqrt_succ_sub_ge {N x : ℝ} (hx0 : 0 < x) (hx : x + 1 ≤ 4 * N) :
    1 / (4 * Real.sqrt N) ≤ Real.sqrt (x + 1) - Real.sqrt x := by
  have hprod : (Real.sqrt (x + 1) - Real.sqrt x) * (Real.sqrt (x + 1) + Real.sqrt x) = 1 := by
    have h1 := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ x + 1)
    have h2 := Real.sq_sqrt hx0.le
    nlinarith
  have hs : Real.sqrt x ≤ Real.sqrt (x + 1) := Real.sqrt_le_sqrt (by linarith)
  have h4 : Real.sqrt (x + 1) ≤ 2 * Real.sqrt N := by
    rw [show (2 : ℝ) * Real.sqrt N = Real.sqrt (4 * N) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hx
  have hpos : 0 < Real.sqrt (x + 1) + Real.sqrt x := by
    have := Real.sqrt_pos.2 hx0; linarith
  have hd : Real.sqrt (x + 1) - Real.sqrt x = 1 / (Real.sqrt (x + 1) + Real.sqrt x) := by
    field_simp; linarith
  rw [hd]
  exact one_div_le_one_div_of_le hpos (by linarith)

lemma csum_triv (c : ℕ) {N : ℝ} (hN : 20 * ((2 : ℕ) + 2 : ℝ) ≤ N) (k : ℤ) (β : ℝ) :
    ‖Csum c (boxR N 2) (fun n => etaR N n) k β‖ ≤ 3 * N := by
  have bf := boxFacts (N := N) (A := 2) (by exact_mod_cast hN)
  unfold Csum
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ n ∈ boxR N 2, ‖((etaR N n : ℝ) : ℂ) * eAdd ((n : ℝ) * k / c + β * Real.sqrt n)‖
      ≤ 1 := by
    intro n _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (etaR_nonneg _ _)]
    rw [Kl.norm_eAdd, mul_one]; exact etaR_le_one _ _
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_one, boxR, Int.card_Icc]
  have hab : boxA N ≤ boxB N + 2 := by have := bf.hab; omega
  have : ((boxB N + (2 : ℕ) + 1 - boxA N).toNat : ℝ) = (boxB N : ℝ) + (2 : ℕ) - boxA N + 1 := by
    rw [show ((boxB N + (2 : ℕ) + 1 - boxA N).toNat : ℝ) =
      (((boxB N + (2 : ℕ) + 1 - boxA N).toNat : ℤ) : ℝ) by norm_cast,
      Int.toNat_of_nonneg (by omega)]
    push_cast; ring
  rw [this]; exact bf.hlen

theorem p3_diag : ∃ K : ℝ, 0 < K ∧ ∀ {N : ℝ}, 80 ≤ N → ∀ (c : ℕ), ∀ {β : ℝ}, β ≠ 0 →
    |β| ≤ Real.sqrt N / 2 →
    ‖Csum c (boxR N 2) (fun n => etaR N n) 0 β‖ ≤ K / β ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := etaN_sym 3
  obtain ⟨K', hK'0, hK'⟩ := psi_nsp_K (J := 3) (A := 2) (by omega) (by omega)
    (K0 := 32 * ((3 + 1)! : ℝ)) (by
      have : (1 : ℝ) ≤ ((3 + 1)! : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
      linarith)
  refine ⟨48 * (C + 1) * K' ^ 2, by positivity, ?_⟩
  intro N hN c β hβ0 hβ
  have hN0 : 0 < N := by linarith
  have bf := boxFacts (N := N) (A := 2) (by push_cast; linarith)
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN0.le
  have hb : 0 < |β| := abs_pos.2 hβ0
  set δ := |β| / (4 * Real.sqrt N) with hδdef
  have hδ0 : 0 < δ := by positivity
  have hδ8 : δ ≤ 1 / 8 := by
    rw [hδdef, div_le_iff₀ (by positivity)]; linarith
  have hη := (hC N hN0 (Set.Ioo ((boxA N : ℝ) - (2 : ℕ)) ((boxB N : ℝ) + (2 : ℕ))) isOpen_Ioo).mono
    (D' := 4 / N) (by positivity) le_rfl
    (div_le_div_of_nonneg_right (by norm_num) hN0.le)
  -- the drift `|β| d` lies in `[δ, 1 - δ]`
  have hdr : ∀ x ∈ Set.Ioo ((boxA N : ℝ) - (2 : ℕ)) ((boxB N : ℝ) + (2 : ℕ)),
      δ ≤ |β| * (Real.sqrt (x + 1) - Real.sqrt x) ∧
      |β| * (Real.sqrt (x + 1) - Real.sqrt x) ≤ 1 - δ := by
    intro x hx
    have hx4 : N / 4 < x := lt_of_le_of_lt bf.hlo4 hx.1
    have hx1 : x + 1 ≤ 4 * N := by linarith [hx.2, bf.hhi]
    obtain ⟨_, hs1⟩ := sqrt_succ_sub_le hN0 hx4
    have hs2 := sqrt_succ_sub_ge (by linarith) hx1
    constructor
    · calc δ = |β| * (1 / (4 * Real.sqrt N)) := by rw [hδdef]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs2 hb.le
    · have : |β| * (Real.sqrt (x + 1) - Real.sqrt x) ≤ 1 / 2 := by
        calc |β| * (Real.sqrt (x + 1) - Real.sqrt x) ≤ |β| * (1 / Real.sqrt N) :=
              mul_le_mul_of_nonneg_left hs1 hb.le
          _ = |β| / Real.sqrt N := by ring
          _ ≤ 1 / 2 := by rw [div_le_iff₀ hsN]; linarith
      linarith
  have hβT : |β| * (2 * Real.sqrt N * ((3 + 1)! : ℝ) * (4 / N)) ≤ 32 * ((3 + 1)! : ℝ) * δ := by
    apply le_of_eq
    rw [hδdef, show (4 : ℝ) / N = 4 / (Real.sqrt N * Real.sqrt N) by rw [hsq]]
    field_simp; ring
  have key : ‖∑ m ∈ Finset.Icc (boxA N) (boxB N + (2 : ℕ)),
      etaN N m * ePhase (psi (((0 : ℤ) : ℝ) / c) β) m‖ ≤
      ((boxB N : ℝ) + (2 : ℕ) - boxA N + 1) * (C * (K' / (δ * N)) ^ 2) := by
    rcases lt_or_gt_of_ne hβ0 with hneg | hpos
    · refine hK' hN0 bf.hlo4 bf.hhi hη hC0 bf.hab bf.hla bf.hbh bf.hsupp
        (κ := ((0 : ℤ) : ℝ) / c) (β := β) (δ := δ) (j := -1) hδ0 (by linarith) hβT ?_
      intro x hx
      obtain ⟨h1, h2⟩ := hdr x hx
      rw [abs_of_neg hneg] at h1 h2
      rw [neg_mul] at h1 h2
      push_cast; rw [zero_div, zero_add]; constructor <;> linarith
    · refine hK' hN0 bf.hlo4 bf.hhi hη hC0 bf.hab bf.hla bf.hbh bf.hsupp
        (κ := ((0 : ℤ) : ℝ) / c) (β := β) (δ := δ) (j := 0) hδ0 (by linarith) hβT ?_
      intro x hx
      obtain ⟨h1, h2⟩ := hdr x hx
      rw [abs_of_pos hpos] at h1 h2
      push_cast; rw [zero_div, zero_add]; constructor <;> linarith
  rw [csum_eq_psi c _ N 0 β]
  refine key.trans ?_
  have hlen0 : (0 : ℝ) ≤ (boxB N : ℝ) + (2 : ℕ) - boxA N + 1 := by
    have : (boxA N : ℝ) ≤ boxB N := by exact_mod_cast bf.hab
    push_cast; linarith
  have hδN : δ * N = |β| * Real.sqrt N / 4 := by
    calc δ * N = |β| / (4 * Real.sqrt N) * (Real.sqrt N * Real.sqrt N) := by rw [hsq]
      _ = _ := by field_simp
  have e : (|β| * Real.sqrt N / 4) ^ 2 = β ^ 2 * N / 16 := by
    rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt hN0.le]; ring
  calc ((boxB N : ℝ) + (2 : ℕ) - boxA N + 1) * (C * (K' / (δ * N)) ^ 2)
      ≤ (3 * N) * (C * (K' / (δ * N)) ^ 2) := by gcongr; exact bf.hlen
    _ = 48 * C * K' ^ 2 / β ^ 2 := by
        rw [hδN, div_pow K', e]
        have : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ0
        field_simp; ring
    _ ≤ 48 * (C + 1) * K' ^ 2 / β ^ 2 := by gcongr; linarith

end Goldbach1745928.V7.Spectral.P3
