import Goldbach1745928.V7.Lichtman.DispersionL46Proof
import Goldbach1745928.V7.Lichtman.Lemma51Thm

/-!
# Lemma 5.1 and Lemma 4.6 with constants uniform in the gap exponent `Cl`

The proofs of `lemma51O_of_thm18` (sinb) and `e3Bound_of_lemma51O_proved` use the gap
`|n₁ - n₂| ≥ N/(log x)^Cl` only through `n₁ ≠ n₂`, so their constants do not depend on `Cl`.
This file restates both with `Cl` quantified after `x` (`LichtmanLemma51OU`, `E3BoundU`), so
the dispersion step may use the gap `N x^{-η}` (i.e. `Cl = η log x / log log x`).
The proofs are copies of the originals with `Cl` moved.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real Filter Goldbach1745928.V7.Spectral
open LiLiuPrereqFouvry.CoprimePartition

noncomputable section

open scoped Classical

/-- `LichtmanLemma51O` with constants uniform in `Cl`. -/
def LichtmanLemma51OU : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ c₀ : ℝ, 1 ≤ c₀ →
  ∃ K X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ Cl : ℝ,
  ∀ N M Q Q' R S H' B₂ : ℝ, 1 ≤ N → 1 ≤ M → 1 / 2 ≤ Q → 1 / 2 ≤ R → 1 ≤ S →
    x ≤ c₀ * (N * M) → N * M ≤ c₀ * x →
    Q < N / x ^ ε → Q' ≤ 2 * Q → H' ≤ x ^ (ε / 100) * Q * R ^ 2 * S ^ 2 / M →
    N ^ 2 * R ^ 2 * S < x ^ (1 - 7 * ε) →
  ∀ a : ℤ, a ≠ 0 → (|(a : ℝ)|) < x ^ (1 + ε) →
    (|(a : ℝ)|) ^ lichtmanTheta * N * R ^ 2 * S ^ 5 * Q < x ^ (2 - 14 * ε) →
    (N * R / S) ^ (2 * lichtmanTheta) * N * R ^ 2 * S ^ 5 * Q < x ^ (2 - 14 * ε) →
  ∀ d : ℕ, 1 ≤ d → d.Coprime a.natAbs →
  ∀ 𝒩 : Set (ℕ × ℕ), CrossCoprime 𝒩 →
  ∀ (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℂ) (l : ℕ → ℂ) (η : ℤ → ℂ),
    (∀ o, ‖w o‖ ≤ 1 / (((o.1 * o.2.1 * o.2.2.1 * o.2.2.2.1 : ℕ) : ℝ) * S)) →
    (∀ o, w o ≠ 0 → outerO a d N B₂ Cl x 𝒩 o) →
    (∀ s, ‖l s‖ ≤ 1) → (∀ h, ‖η h‖ ≤ 1) →
    ‖lemma51Outer w l η a d N Q Q' R S H'‖ ≤ K * N ^ 2 / (Q * x ^ ε)


theorem lemma51OU_of_thm18 (h : Spectral.LichtmanThm18Q1) : LichtmanLemma51OU := by
  obtain ⟨K0, hK0, hT18⟩ := h
  refine ⟨1 / 100, by norm_num, fun ε hε hε1 c₀ hc₀ => ?_⟩
  have hε0 : 0 < min 1 (ε / (1000 * (K0 + 1))) := lt_min one_pos (by positivity)
  have hε01 : min 1 (ε / (1000 * (K0 + 1))) ≤ 1 := min_le_left _ _
  have hKε : K0 * min 1 (ε / (1000 * (K0 + 1))) ≤ ε / 1000 := by
    have h1 : min 1 (ε / (1000 * (K0 + 1))) ≤ ε / (1000 * (K0 + 1)) := min_le_right _ _
    calc K0 * min 1 (ε / (1000 * (K0 + 1))) ≤ (K0 + 1) * (ε / (1000 * (K0 + 1))) :=
          mul_le_mul (by linarith) h1 hε0.le (by linarith)
      _ = ε / 1000 := by field_simp
  obtain ⟨Cst, hCst⟩ := hT18 (ε / 1000) (by positivity) _ hε0 lB
  obtain ⟨A1, hA1, hτ⟩ := tau_const2 (η := ε / 1000) (by positivity)
  obtain ⟨A2, hA2, hnsd⟩ := nsd_const (η := ε / 1000) (by positivity)
  obtain ⟨Kl, hKl, hlog⟩ := log_const (η := ε / 1000) (by positivity) (by linarith)
  refine ⟨Real.sqrt (3072 * A3c A1 A2 c₀ (max Cst 0)),
    max (max 410 (c₀ ^ (1 / (6 * ε)))) ((4 : ℝ) ^ (1 / ε)),
    fun x hx Cl N M Q Q' R S H' B₂ hN hM hQ hR hS hxNM _ hQN hQ' hH' h51 a ha haX h52 h53
      d hd _ 𝒩 _ w l η hw hsupp hl hη => ?_⟩
  have hx' : max 410 (c₀ ^ (1 / (6 * ε))) ≤ x := le_trans (le_max_left _ _) hx
  have hx410 : 410 ≤ x := le_trans (le_max_left _ _) hx'
  have hc6 := c6_of_large hc₀ hε (le_trans (le_max_right _ _) hx')
  have hx4 : (4 : ℝ) ≤ x ^ ε := by
    have h0 : 0 ≤ (4 : ℝ) ^ (1 / ε) := by positivity
    have := Real.rpow_le_rpow h0 (le_trans (le_max_right _ _) hx) hε.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hε.ne', Real.rpow_one] at this
  have hN2 : 2 ≤ N := by
    have hxp : 0 < x ^ ε := by positivity
    have := (lt_div_iff₀ hxp).mp hQN
    nlinarith
  have hNR : 1 ≤ N * R := by nlinarith
  have hQ0 : 0 < Q := by linarith
  have hxe : 0 < x ^ ε := by positivity
  rcases lt_or_ge H' 1 with hH1 | hH1
  · rw [lemma51Outer_eq_zero w l η a d N Q Q' R S H' hH1, norm_zero]
    positivity
  have key := lemma51_fixed hK0 hε hε1 hε0 hε01 hKε (le_max_right Cst 0)
    (h18_nonneg (hCst)) hτ hnsd hlog hA1 hc₀ Cl hx410 hc6 hN hM hQ hR hNR hS hxNM hQN hQ' hH' hH1
    h51 ha haX h52 h53 hd 𝒩 (B₁ := 0) (B₂ := B₂)
  have key := key.2 w l η (w_bound_oBox hQ0 (by linarith) (by linarith) hw) hsupp hl hη
  rw [← le_div_iff₀ hxe] at key
  calc _ ≤ _ := key
    _ = _ := by field_simp


/-- `E3Bound` with constants uniform in `Cl`. -/
def E3BoundU : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ c₀ : ℝ, 1 ≤ c₀ →
  ∃ K X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x → ∀ Cl : ℝ,
  ∀ (N M Q E F S R : ℝ) (a : ℤ), CoreScales ε c₀ x N M Q E F S R a →
  ∀ (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ), CoreCoeffs x a α β γ c c' →
  ∀ e ∈ dyadic E, ∀ f ∈ dyadic F,
    ‖dispE3 α c c' a e f N M Q S R (dispH2 ε x M Q E F S R) Cl x‖ ≤
      K * N ^ 2 / (Q * x ^ (ε / 4))


set_option maxHeartbeats 1000000 in
theorem e3BoundU_of_lemma51OU (h51 : LichtmanLemma51OU) : E3BoundU := by
  obtain ⟨ε₁, hε₁, H51⟩ := h51
  refine ⟨min ε₁ 1, lt_min hε₁ one_pos, ?_⟩
  intro ε hε hεlt c₀ hc₀
  have hεε₁ : ε < ε₁ := lt_of_lt_of_le hεlt (min_le_left _ _)
  obtain ⟨K₁, X₁, HK⟩ := H51 (9 * ε / 10) (by positivity) (by linarith) c₀ hc₀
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
  intro x hx Cl N M Q E F S R a hsc α β γ c c' hcf e he f hf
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
    refine (HK x hxX₁ Cl N M Q (2 * Q) R S H (4 * R * S) hsc.hN hsc.hM hsc.hQ hsc.hR hS1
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
