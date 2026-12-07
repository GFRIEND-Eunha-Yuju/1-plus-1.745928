import Goldbach1745928.V7.Lichtman.Prop52Statement

/-!
# V7 §3.6: the eventual size facts used for a small-slot box
-/

open Filter

namespace Goldbach1745928.V7.Transfer

theorem ev_rpow_gap {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (c d : ℝ) :
    ∀ᶠ N : ℕ in atTop, c * (N : ℝ) ^ a + d ≤ (N : ℝ) ^ b := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (|c| + |d|), eventually_ge_atTop 1] with N hN hN1
  simp only [Function.comp] at hN
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h1 : 1 ≤ (N : ℝ) ^ a := Real.one_le_rpow hN1' ha
  have hsplit : (N : ℝ) ^ b = (N : ℝ) ^ a * (N : ℝ) ^ (b - a) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  rw [hsplit]
  calc c * (N : ℝ) ^ a + d ≤ |c| * (N : ℝ) ^ a + |d| * (N : ℝ) ^ a := by
        have := mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith : (0 : ℝ) ≤ N ^ a)
        have := le_mul_of_one_le_right (abs_nonneg d) h1
        linarith [le_abs_self d]
    _ = (N : ℝ) ^ a * (|c| + |d|) := by ring
    _ ≤ (N : ℝ) ^ a * (N : ℝ) ^ (b - a) := mul_le_mul_of_nonneg_left hN (by linarith)

theorem ev_logpow_le' {κ : ℝ} (hκ : 0 < κ) (r K : ℝ) :
    ∀ᶠ N : ℕ in atTop, K * Real.log N ^ r ≤ (N : ℝ) ^ κ := by
  have hc : 0 < 1 / (|K| + 1) := by positivity
  have h := tendsto_natCast_atTop_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop r hκ).bound hc)
  filter_upwards [h, eventually_ge_atTop 1] with N hN hN1
  simp only [Real.norm_eq_abs] at hN
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hLr : 0 ≤ Real.log N ^ r := Real.rpow_nonneg (Real.log_nonneg hN1') _
  have hNk : 0 ≤ (N : ℝ) ^ κ := by positivity
  rw [abs_of_nonneg hLr, abs_of_nonneg hNk] at hN
  have hK1 : 0 < |K| + 1 := by positivity
  calc K * Real.log N ^ r ≤ (|K| + 1) * Real.log N ^ r :=
        mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) hLr
    _ ≤ (|K| + 1) * (1 / (|K| + 1) * (N : ℝ) ^ κ) := mul_le_mul_of_nonneg_left hN hK1.le
    _ = (N : ℝ) ^ κ := by field_simp

theorem ev_z0_lt {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ N : ℕ in atTop,
      ∀ x : ℝ, (N : ℝ) ^ (1 / 2 : ℝ) ≤ x → x ≤ N → Lichtman.z0 x < (N : ℝ) ^ κ - 1 / 2 := by
  have hll := ((Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).comp
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop))
  filter_upwards [hll.eventually_ge_atTop (max 1 (2 / κ + 1)),
    ev_rpow_gap (by linarith : 0 ≤ κ / 2) (by linarith : κ / 2 < κ) 1 1,
    eventually_ge_atTop 1] with N hl hgap hN1 x hx1 hxN
  simp only [Function.comp] at hl
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set s := (N : ℝ) ^ (1 / 2 : ℝ) with hs
  have hl1 : 1 ≤ Real.log (Real.log s) := (le_max_left _ _).trans hl
  have hs1 : 1 ≤ s := Real.one_le_rpow hN1' (by norm_num)
  have hls0 : 0 ≤ Real.log s := Real.log_nonneg hs1
  have hls : 0 < Real.log s := by
    rcases hls0.lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at hl1; linarith
  have hx1' : 1 ≤ x := hs1.trans hx1
  have hlx : Real.log s ≤ Real.log x := Real.log_le_log (by linarith) hx1
  have hllx : Real.log (Real.log s) ≤ Real.log (Real.log x) := Real.log_le_log hls hlx
  set l := Real.log (Real.log x) with hldef
  have hl₁ : 1 ≤ l := hl1.trans hllx
  have hlarge : 2 / κ < l := by
    have h := ((le_max_right 1 (2 / κ + 1)).trans hl).trans hllx
    linarith
  have hpow : l ≤ l ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hl₁ (by decide : (1 : ℕ) ≤ 3)
  have hl3 : 0 < l ^ 3 := by positivity
  have hexp : 1 / l ^ 3 ≤ κ / 2 := by
    rw [div_le_iff₀ hl3]
    have := (div_lt_iff₀ hκ).mp (hlarge.trans_le hpow)
    linarith
  have h1 : Lichtman.z0 x ≤ x ^ (κ / 2) := by
    unfold Lichtman.z0
    exact Real.rpow_le_rpow_of_exponent_le hx1' hexp
  have h2 : x ^ (κ / 2) ≤ (N : ℝ) ^ (κ / 2) :=
    Real.rpow_le_rpow (by linarith) hxN (by linarith)
  linarith

theorem eventually_small_facts {κ B δ ε : ℝ} (hκ : 0 < κ) (_hB : 0 < B) (_hδ : 0 < δ)
    (hδκ : δ ≤ κ / 4) (hδ1 : δ ≤ 1 / 1000) (hε : 0 < ε) (hεδ : ε ≤ δ / 100) (X K : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      2 ≤ N ∧ K ≤ Real.log N ∧ 2 ≤ Real.log N ∧
      (N : ℝ) ^ (3 * δ) + 2 ≤ (N : ℝ) ^ κ ∧
      2 * (N : ℝ) ^ (1 / 3 + δ / 8) + 1 ≤ (N : ℝ) ^ (1 / 3 + δ / 4) ∧
      4 * Real.log N ^ B * (N : ℝ) ^ (1 / 3 + δ / 4) ≤ N ∧
      4 * Real.log N ^ B ≤ (N : ℝ) ^ (ε / 8) ∧
      X ≤ (N : ℝ) ^ (1 / 2 : ℝ) ∧
      ∀ x : ℝ, (N : ℝ) ^ (1 / 2 : ℝ) ≤ x → x ≤ N → Lichtman.z0 x < (N : ℝ) ^ κ - 1 / 2 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsq := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, hlog.eventually_ge_atTop (max K 2),
    ev_rpow_gap (by linarith : 0 ≤ 3 * δ) (by linarith : 3 * δ < κ) 1 2,
    ev_rpow_gap (by linarith : 0 ≤ 1 / 3 + δ / 8) (by linarith : 1 / 3 + δ / 8 < 1 / 3 + δ / 4)
      2 1,
    ev_logpow_le' (by linarith : (0 : ℝ) < 2 / 3 - δ / 4) B 4,
    ev_logpow_le' (by linarith : (0 : ℝ) < ε / 8) B 4,
    hsq.eventually_ge_atTop X, ev_z0_lt hκ] with N hN2 hL h3 h4 h5 h6 h7 h8
  simp only [Function.comp] at hL h7
  refine ⟨hN2, (le_max_left _ _).trans hL, (le_max_right _ _).trans hL, by simpa using h3, h4,
    ?_, h6, h7, h8⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsplit : (N : ℝ) = (N : ℝ) ^ (2 / 3 - δ / 4) * (N : ℝ) ^ (1 / 3 + δ / 4) := by
    rw [← Real.rpow_add hN0]; norm_num
  conv_rhs => rw [hsplit]
  exact mul_le_mul_of_nonneg_right h5 (by positivity)

theorem natLog_add_two_le {N : ℕ} (hN : 2 ≤ Real.log N) :
    ((Nat.log 2 N + 2 : ℕ) : ℝ) ≤ 3 * Real.log N := by
  have hN0 : N ≠ 0 := by
    rintro rfl; simp at hN; linarith
  have hpow : ((2 : ℝ) ^ Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN0
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have h2 := Real.log_two_gt_d9
  have hk0 : (0 : ℝ) ≤ Nat.log 2 N := by positivity
  push_cast
  nlinarith

theorem final_absorb {L N K₀ A : ℝ} (hL : 1 ≤ L) (hN : 0 ≤ N) (hK : K₀ ≤ L) (_hK0 : 0 ≤ K₀) :
    K₀ * L ^ 4 * (N / L ^ (|A| + 5)) ≤ N / L ^ A := by
  have hL0 : 0 < L := by linarith
  have hsplit : L ^ (|A| + 5) = L ^ |A| * L * L ^ 4 := by
    rw [show |A| + 5 = |A| + 1 + 4 by ring, Real.rpow_add hL0, Real.rpow_add hL0,
      Real.rpow_one]
    norm_cast
  have hLA : 0 < L ^ |A| := Real.rpow_pos_of_pos hL0 _
  have hL4 : 0 < L ^ 4 := by positivity
  have heq : K₀ * L ^ 4 * (N / L ^ (|A| + 5)) = (K₀ / L) * (N / L ^ |A|) := by
    rw [hsplit]; field_simp
  rw [heq]
  have h1 : K₀ / L ≤ 1 := (div_le_one hL0).mpr hK
  have h2 : N / L ^ |A| ≤ N / L ^ A :=
    div_le_div_of_nonneg_left hN (Real.rpow_pos_of_pos hL0 _)
      (Real.rpow_le_rpow_of_exponent_le hL (le_abs_self A))
  have h3 : 0 ≤ N / L ^ |A| := by positivity
  calc K₀ / L * (N / L ^ |A|) ≤ 1 * (N / L ^ |A|) :=
        mul_le_mul_of_nonneg_right h1 h3
    _ ≤ N / L ^ A := by rw [one_mul]; exact h2

theorem log_lower_bound {N x C A' : ℝ} (hN : 1 < N) (hA' : 0 < A')
    (hx1 : N ^ (1 / 2 : ℝ) ≤ x) (hxN : x ≤ N) :
    C * x / Real.log x ^ A' ≤ |C| * 2 ^ A' * (N / Real.log N ^ A') := by
  have hN0 : 0 < N := by linarith
  have hs : 1 < N ^ (1 / 2 : ℝ) := Real.one_lt_rpow hN (by norm_num)
  have hx : 1 < x := hs.trans_le hx1
  have hlN : 0 < Real.log N := Real.log_pos hN
  have hlx : (1 / 2) * Real.log N ≤ Real.log x := by
    have := Real.log_le_log (by linarith) hx1
    rwa [Real.log_rpow hN0] at this
  have hP : 0 < (1 / 2 : ℝ) * Real.log N := by positivity
  have hpow : ((1 / 2 : ℝ) * Real.log N) ^ A' ≤ Real.log x ^ A' :=
    Real.rpow_le_rpow hP.le hlx hA'.le
  rw [Real.mul_rpow (by norm_num) hlN.le, Real.div_rpow (by norm_num) (by norm_num),
    Real.one_rpow] at hpow
  have h2 : 0 < (2 : ℝ) ^ A' := by positivity
  have hLN : 0 < Real.log N ^ A' := Real.rpow_pos_of_pos hlN _
  have hLx : 0 < Real.log x ^ A' := lt_of_lt_of_le (by positivity) hpow
  calc C * x / Real.log x ^ A' ≤ |C| * x / Real.log x ^ A' := by
        gcongr; exact le_abs_self C
    _ ≤ |C| * N / (1 / 2 ^ A' * Real.log N ^ A') := by
        apply div_le_div₀ (by positivity) (by gcongr) (by positivity) hpow
    _ = |C| * 2 ^ A' * (N / Real.log N ^ A') := by field_simp

end Goldbach1745928.V7.Transfer
