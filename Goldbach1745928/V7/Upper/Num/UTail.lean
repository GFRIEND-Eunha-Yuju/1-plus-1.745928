import Goldbach1745928.V7.Upper.Num.USound

/-! # The tail `z ≤ 1/500` of the `U` integral

On `D`, `T₃ - x - y ≥ v(x) - 2x ≥ 1/6`, so `B ≥ 1/(6z) - 1`; `𝔣(A) - 𝔣(B) ≤ e² e^{-B}`,
`e^{-u} ≤ 20!/u^{20}` and `x y z² ≥ z⁴` give `hU ≤ e³ 20! 6^{20} z^{16}`. -/

namespace Goldbach1745928.V7.Upper.Num

open Set MeasureTheory ENNReal Sieve ULeaf

noncomputable def zT : ℝ := 1 / 500

theorem vCap_sub (x : ℝ) (_hx0 : 0 ≤ x) (hx : x ≤ ρU) : 1 / 6 + 2 * x ≤ vCap x := by
  simp only [ρU] at hx
  unfold vCap
  refine le_min (le_min ?_ ?_) ?_ <;> linarith

theorem exp_neg_le_fact {u : ℝ} (hu : 0 < u) (n : ℕ) :
    Real.exp (-u) ≤ n.factorial / u ^ n := by
  have h := Real.pow_div_factorial_le_exp (x := u) hu.le n
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
  exact h

theorem exp3_le : Real.exp 1 * Real.exp 2 ≤ 21 := by
  have h := Real.exp_one_lt_d9
  have h0 := Real.exp_pos 1
  have h2 := exp2_le
  nlinarith

/-- The constant `e³ 20! 6^{20} (1/500)^{16}` (rounded up). -/
def CT : ℚ := 21 * (Nat.factorial 20 : ℚ) * 6 ^ 20 * (1 / 500) ^ 16

theorem tail_pointwise {t : Fin 3 → ℝ} (hD : t ∈ threeMarkDomain) (hz : t 2 ≤ zT) :
    hU t ≤ (CT : ℝ) := by
  obtain ⟨h2, h21, h10, h0ρ⟩ := hD
  have h1 : 0 < t 1 := h2.trans h21
  have h0 : 0 < t 0 := h1.trans h10
  set z := t 2
  have hzT : z ≤ 1 / 500 := hz
  set X := (T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2)) / z
  set u := 1 / (6 * z)
  have hu : 0 < u := by positivity
  have hX : u - 1 ≤ X := by
    have hv := vCap_sub (t 0) h0.le h0ρ.le
    have hT := vCap_le_T3 (t 0) (t 1) (t 2)
    have : 1 / 6 + z ≤ T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2) + 2 * z := by linarith
    simp only [X, u]
    rw [le_div_iff₀ h2]
    field_simp
    linarith
  have hu83 : 83 ≤ u := by
    simp only [u]; rw [le_div_iff₀ (by positivity)]; linarith
  -- numerator bound
  have hA : vf ((ΘU - (t 0 + t 1 + t 2)) / z) ≤ 1 / normConst := by
    rcases le_or_gt 1 ((ΘU - (t 0 + t 1 + t 2)) / z) with h | h
    · exact vf_le_limit h
    · rw [vf_eq_zero (by linarith)]; exact (div_pos one_pos normConst_pos).le
  have hB := abs_le.mp (abs_vf_sub_limit_le (s := X) (by linarith))
  have hE1 : Real.exp (-X) ≤ Real.exp 1 * Real.exp (-u) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
  have hE2 := exp_neg_le_fact hu 20
  have hnum : vf ((ΘU - (t 0 + t 1 + t 2)) / z) - vf X ≤
      Real.exp 1 * Real.exp 2 * ((Nat.factorial 20 : ℝ) / u ^ 20) := by
    have : Real.exp 2 * Real.exp (-X) ≤ Real.exp 2 * (Real.exp 1 * ((Nat.factorial 20 : ℝ) / u ^ 20)) :=
      mul_le_mul_of_nonneg_left (hE1.trans (mul_le_mul_of_nonneg_left hE2 (Real.exp_pos 1).le))
        (Real.exp_pos 2).le
    nlinarith [hB.1]
  have hu20 : (Nat.factorial 20 : ℝ) / u ^ 20 = (Nat.factorial 20 : ℝ) * 6 ^ 20 * z ^ 20 := by
    simp only [u]; field_simp
  rw [hu20] at hnum
  have hnn := num_nonneg t h1.le h2
  -- denominator
  have hden : z ^ 4 ≤ t 0 * t 1 * z ^ 2 := by
    have a : z * z ≤ t 0 * t 1 := mul_le_mul (h21.trans h10).le h21.le h2.le h0.le
    nlinarith [sq_nonneg z]
  have hz4 : 0 < z ^ 4 := by positivity
  unfold hU
  calc (vf ((ΘU - (t 0 + t 1 + t 2)) / t 2) - vf X) / (t 0 * t 1 * t 2 ^ 2)
      ≤ (vf ((ΘU - (t 0 + t 1 + t 2)) / t 2) - vf X) / z ^ 4 :=
        div_le_div_of_nonneg_left hnn hz4 hden
    _ ≤ Real.exp 1 * Real.exp 2 * ((Nat.factorial 20 : ℝ) * 6 ^ 20 * z ^ 20) / z ^ 4 :=
        div_le_div_of_nonneg_right hnum hz4.le
    _ = Real.exp 1 * Real.exp 2 * ((Nat.factorial 20 : ℝ) * 6 ^ 20 * z ^ 16) := by
        field_simp
    _ ≤ 21 * ((Nat.factorial 20 : ℝ) * 6 ^ 20 * (1 / 500) ^ 16) := by
        have : z ^ 16 ≤ (1 / 500 : ℝ) ^ 16 := pow_le_pow_left₀ h2.le hzT 16
        have hf : (0 : ℝ) ≤ (Nat.factorial 20 : ℝ) * 6 ^ 20 := by positivity
        exact mul_le_mul exp3_le (mul_le_mul_of_nonneg_left this hf) (by positivity) (by norm_num)
    _ = (CT : ℝ) := by simp [CT]; ring

/-- The tail bound. -/
theorem tail_le :
    ∫⁻ t in {t : Fin 3 → ℝ | t 2 ≤ zT} ∩ threeMarkDomain, ENNReal.ofReal (hU t) ≤
      ENNReal.ofReal (1 / 10 ^ 9) := by
  set S := {t : Fin 3 → ℝ | t 2 ≤ zT} ∩ threeMarkDomain
  have hSm : MeasurableSet S :=
    (measurableSet_le (measurable_pi_apply 2) measurable_const).inter measurableSet_threeMarkDomain
  set b : Fin 3 → ℝ := ![ρU, ρU, zT]
  have hsub : S ⊆ Icc 0 b := by
    rintro t ⟨hz, h2, h21, h10, h0ρ⟩
    simp only [mem_ofPred_eq] at hz
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp [b] <;> linarith
  calc ∫⁻ t in S, ENNReal.ofReal (hU t)
      ≤ ∫⁻ _t in S, ENNReal.ofReal (CT : ℝ) :=
        setLIntegral_mono' hSm fun t ht => ENNReal.ofReal_le_ofReal (tail_pointwise ht.2 ht.1)
    _ = ENNReal.ofReal (CT : ℝ) * volume S := setLIntegral_const _ _
    _ ≤ ENNReal.ofReal (CT : ℝ) * volume (Icc (0 : Fin 3 → ℝ) b) := by gcongr
    _ = ENNReal.ofReal ((CT : ℝ) * (ρU * ρU * zT)) := by
        rw [Real.volume_Icc_pi, Fin.prod_univ_three]
        simp only [b, Pi.zero_apply, sub_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        rw [← ENNReal.ofReal_mul (by norm_num [ρU]), ← ENNReal.ofReal_mul (by
          norm_num [ρU]), ← ENNReal.ofReal_mul (by simp only [CT]; positivity)]
    _ ≤ ENNReal.ofReal (1 / 10 ^ 9) := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [CT, ρU, zT]; push_cast; norm_num [Nat.factorial]

end Goldbach1745928.V7.Upper.Num
