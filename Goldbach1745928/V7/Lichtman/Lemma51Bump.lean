import Mathlib

/-!
# Lemma 5.1: one-variable cut-offs with scale-uniform derivative bounds

`MBd φ M`: `|φ^{(k)}(t)| ≤ M_k t^{-k}` for `t > 0`.  Built from `σ = Real.smoothTransition`:
`σ(ut - v)` and `σ(v - ut)` satisfy `MBd` with `M_k = S_k (1+v)^k`, independent of `u > 0`.
-/

namespace Goldbach1745928.V7.Lichtman

open Real

noncomputable section

local notation "σ" => Real.smoothTransition

theorem sigma_contDiff : ContDiff ℝ (⊤ : ℕ∞) σ := Real.smoothTransition.contDiff

theorem iteratedDeriv_sigma_eq_zero {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : x < 0 ∨ 1 < x) :
    iteratedDeriv k σ x = 0 := by
  rcases hx with hx | hx
  · have hE : Set.EqOn σ (fun _ => (0 : ℝ)) (Set.Iio 0) := fun y hy =>
      Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [hE.iteratedDeriv_of_isOpen isOpen_Iio k hx, iteratedDeriv_const, if_neg (by omega)]
  · have hE : Set.EqOn σ (fun _ => (1 : ℝ)) (Set.Ioi 1) := fun y hy =>
      Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [hE.iteratedDeriv_of_isOpen isOpen_Ioi k hx, iteratedDeriv_const, if_neg (by omega)]

theorem sigma_deriv_bound : ∃ S : ℕ → ℝ, (∀ k, 1 ≤ S k) ∧ ∀ k x, |iteratedDeriv k σ x| ≤ S k := by
  have : ∀ k : ℕ, ∃ s : ℝ, 1 ≤ s ∧ ∀ x, |iteratedDeriv k σ x| ≤ s := by
    intro k
    have hc : Continuous (iteratedDeriv k σ) := sigma_contDiff.continuous_iteratedDeriv k
      (by exact_mod_cast le_top)
    obtain ⟨s, hs⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    refine ⟨max s 1, le_max_right _ _, fun x => ?_⟩
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · have := hs x hx
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp only [iteratedDeriv_zero]
        rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
        exact (Real.smoothTransition.le_one x).trans (le_max_right _ _)
      · have : x < 0 ∨ 1 < x := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hx; exact hx
        rw [iteratedDeriv_sigma_eq_zero hk this, abs_zero]
        exact zero_le_one.trans (le_max_right _ _)
  choose S hS1 hS using this
  exact ⟨S, hS1, hS⟩

/-- Scale-uniform derivative bounds. -/
def MBd (φ : ℝ → ℝ) (M : ℕ → ℝ) : Prop :=
  ∀ k t, 0 < t → |iteratedDeriv k φ t| ≤ M k / t ^ k

theorem iteratedDeriv_up (u v : ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun t => σ (u * t - v)) t = u ^ k * iteratedDeriv k σ (u * t - v) := by
  have h1 : ContDiff ℝ k (fun z => σ (z - v)) :=
    (sigma_contDiff.comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast le_top)
  have := iteratedDeriv_comp_const_mul h1 u
  have e := congrFun this t
  rw [e, iteratedDeriv_comp_sub_const]

theorem iteratedDeriv_dn (u v : ℝ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun t => σ (v - u * t)) t =
      u ^ k * ((-1) ^ k * iteratedDeriv k σ (v - u * t)) := by
  have h1 : ContDiff ℝ k (fun z => σ (v - z)) :=
    (sigma_contDiff.comp (contDiff_const.sub contDiff_id)).of_le (by exact_mod_cast le_top)
  have := iteratedDeriv_comp_const_mul h1 u
  have e := congrFun this t
  rw [e, iteratedDeriv_comp_const_sub]
  simp only [smul_eq_mul]

/-- The fixed bounds `S_k` for `σ^{(k)}`. -/
def sigS : ℕ → ℝ := Classical.choose sigma_deriv_bound

theorem sigS_one_le (k : ℕ) : 1 ≤ sigS k := (Classical.choose_spec sigma_deriv_bound).1 k

theorem abs_iteratedDeriv_sigma_le (k : ℕ) (x : ℝ) : |iteratedDeriv k σ x| ≤ sigS k :=
  (Classical.choose_spec sigma_deriv_bound).2 k x

theorem pow_div_bound {u t w : ℝ} (hu : 0 < u) (ht : 0 < t) (_hw : 0 ≤ w) (h : u * t ≤ w) (k : ℕ) :
    u ^ k ≤ w ^ k / t ^ k := by
  rw [le_div_iff₀ (by positivity), ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h k

theorem mBd_up {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    MBd (fun t => σ (u * t - v)) (fun k => sigS k * (1 + v) ^ k) := by
  intro k t ht
  rw [iteratedDeriv_up, abs_mul, abs_pow, abs_of_pos hu]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using abs_iteratedDeriv_sigma_le 0 (u * t - v)
  by_cases hx : u * t - v < 0 ∨ 1 < u * t - v
  · rw [iteratedDeriv_sigma_eq_zero hk hx, abs_zero, mul_zero]
    exact div_nonneg (mul_nonneg (by linarith [sigS_one_le k]) (by positivity)) (by positivity)
  · have h1 : u * t ≤ 1 + v := by
      simp only [not_or, not_lt] at hx; linarith [hx.2]
    have hp := pow_div_bound hu ht (by linarith) h1 k
    calc u ^ k * |iteratedDeriv k σ (u * t - v)| ≤ ((1 + v) ^ k / t ^ k) * sigS k :=
          mul_le_mul hp (abs_iteratedDeriv_sigma_le k _) (abs_nonneg _) (by positivity)
      _ = _ := by ring

theorem mBd_dn {u v : ℝ} (hu : 0 < u) (hv : 0 ≤ v) :
    MBd (fun t => σ (v - u * t)) (fun k => sigS k * (1 + v) ^ k) := by
  intro k t ht
  rw [iteratedDeriv_dn, abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hu, abs_neg, abs_one,
    one_pow, one_mul]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using abs_iteratedDeriv_sigma_le 0 (v - u * t)
  by_cases hx : v - u * t < 0 ∨ 1 < v - u * t
  · rw [iteratedDeriv_sigma_eq_zero hk hx, abs_zero, mul_zero]
    exact div_nonneg (mul_nonneg (by linarith [sigS_one_le k]) (by positivity)) (by positivity)
  · have h1 : u * t ≤ 1 + v := by
      simp only [not_or, not_lt] at hx; linarith [hx.1]
    have hp := pow_div_bound hu ht (by linarith) h1 k
    calc u ^ k * |iteratedDeriv k σ (v - u * t)| ≤ ((1 + v) ^ k / t ^ k) * sigS k :=
          mul_le_mul hp (abs_iteratedDeriv_sigma_le k _) (abs_nonneg _) (by positivity)
      _ = _ := by ring

theorem mBd_mul {φ ψ : ℝ → ℝ} {M M' : ℕ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (h1 : MBd φ M) (h2 : MBd ψ M') :
    MBd (fun t => φ t * ψ t)
      (fun k => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * M i * M' (k - i)) := by
  intro k t ht
  have e : (fun t => φ t * ψ t) = φ * ψ := rfl
  rw [e, iteratedDeriv_mul (hφ.contDiffAt.of_le (by exact_mod_cast le_top))
    (hψ.contDiffAt.of_le (by exact_mod_cast le_top)), Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i hi => ?_))
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [abs_mul, abs_mul, Nat.abs_cast]
  have ea : t ^ k = t ^ i * t ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' hik]
  have hb1 := h1 i t ht
  have hb2 := h2 (k - i) t ht
  have : (k.choose i : ℝ) * M i * M' (k - i) / t ^ k =
      (k.choose i : ℝ) * (M i / t ^ i) * (M' (k - i) / t ^ (k - i)) := by
    rw [ea]; field_simp
  rw [this]
  have hM : 0 ≤ M i / t ^ i := (abs_nonneg _).trans hb1
  exact mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by positivity)) hb2 (abs_nonneg _)
    (by positivity)

/-- Plateau cut-off: `= 1` on `[1/2, Y]`, `= 0` off `(1/4, 2Y)`. -/
def plat (Y : ℝ) (t : ℝ) : ℝ := σ (4 * t - 1) * σ (2 - Y⁻¹ * t)

/-- Bump at scale `T`: `= 1` on `[0.95T, 1.45T]`, `= 0` off `(0.9T, 1.5T)`. -/
def bumpT (T : ℝ) (t : ℝ) : ℝ := σ (20 / T * t - 18) * σ (30 - 20 / T * t)

def platM (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (sigS i * (1 + 1) ^ i) *
    (sigS (k - i) * (1 + 2) ^ (k - i))

def bumpM (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (sigS i * (1 + 18) ^ i) *
    (sigS (k - i) * (1 + 30) ^ (k - i))

theorem contDiff_up (u v : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun t => σ (u * t - v)) :=
  sigma_contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem contDiff_dn (u v : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun t => σ (v - u * t)) :=
  sigma_contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem plat_contDiff (Y : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (plat Y) :=
  (contDiff_up 4 1).mul (contDiff_dn Y⁻¹ 2)

theorem bumpT_contDiff (T : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (bumpT T) :=
  (contDiff_up (20 / T) 18).mul (contDiff_dn (20 / T) 30)

theorem plat_mBd {Y : ℝ} (hY : 0 < Y) : MBd (plat Y) platM :=
  mBd_mul (contDiff_up 4 1) (contDiff_dn Y⁻¹ 2)
    (mBd_up (u := 4) (v := 1) (by norm_num) (by norm_num))
    (mBd_dn (u := Y⁻¹) (v := 2) (by positivity) (by norm_num))

theorem bumpT_mBd {T : ℝ} (hT : 0 < T) : MBd (bumpT T) bumpM :=
  mBd_mul (contDiff_up (20 / T) 18) (contDiff_dn (20 / T) 30)
    (mBd_up (u := 20 / T) (v := 18) (by positivity) (by norm_num))
    (mBd_dn (u := 20 / T) (v := 30) (by positivity) (by norm_num))

theorem sig_mem (x : ℝ) : 0 ≤ σ x ∧ σ x ≤ 1 :=
  ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩

theorem plat_nonneg (Y t : ℝ) : 0 ≤ plat Y t :=
  mul_nonneg (sig_mem _).1 (sig_mem _).1

theorem plat_le_one (Y t : ℝ) : plat Y t ≤ 1 :=
  mul_le_one₀ (sig_mem _).2 (sig_mem _).1 (sig_mem _).2

theorem bumpT_nonneg (T t : ℝ) : 0 ≤ bumpT T t :=
  mul_nonneg (sig_mem _).1 (sig_mem _).1

theorem bumpT_le_one (T t : ℝ) : bumpT T t ≤ 1 :=
  mul_le_one₀ (sig_mem _).2 (sig_mem _).1 (sig_mem _).2

theorem plat_eq_one {Y t : ℝ} (hY : 0 < Y) (h1 : 1 / 2 ≤ t) (h2 : t ≤ Y) : plat Y t = 1 := by
  unfold plat
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le, one_mul]
  have : Y⁻¹ * t ≤ 1 := by rw [inv_mul_le_iff₀ hY]; linarith
  linarith

theorem plat_eq_zero {Y t : ℝ} (hY : 0 < Y) (h : t ≤ 1 / 4 ∨ 2 * Y ≤ t) : plat Y t = 0 := by
  unfold plat
  rcases h with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · have : 2 ≤ Y⁻¹ * t := by rw [le_inv_mul_iff₀ hY]; linarith
    rw [Real.smoothTransition.zero_of_nonpos (x := 2 - Y⁻¹ * t) (by linarith), mul_zero]

theorem bumpT_eq_one {T t : ℝ} (hT : 0 < T) (h1 : 19 / 20 * T ≤ t) (h2 : t ≤ 29 / 20 * T) :
    bumpT T t = 1 := by
  unfold bumpT
  have e : 20 / T * t = 20 * t / T := by ring
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · rw [e]; have : 20 * t / T ≤ 29 := by rw [div_le_iff₀ hT]; linarith
    linarith
  · rw [e]; have : 19 ≤ 20 * t / T := by rw [le_div_iff₀ hT]; linarith
    linarith

theorem bumpT_eq_zero {T t : ℝ} (hT : 0 < T) (h : t ≤ 9 / 10 * T ∨ 3 / 2 * T ≤ t) :
    bumpT T t = 0 := by
  unfold bumpT
  have e : 20 / T * t = 20 * t / T := by ring
  rcases h with h | h
  · have : 20 * t / T ≤ 18 := by rw [div_le_iff₀ hT]; linarith
    rw [Real.smoothTransition.zero_of_nonpos (by rw [e]; linarith), zero_mul]
  · have : 30 ≤ 20 * t / T := by rw [le_div_iff₀ hT]; linarith
    rw [Real.smoothTransition.zero_of_nonpos (x := 30 - 20 / T * t) (by rw [e]; linarith),
      mul_zero]

end

end Goldbach1745928.V7.Lichtman
