import Goldbach1745928.V7.Weight.CertProfile

/-!
# Kernel-checkable rational bounds used by the V7 §5 certificates

* `certExpP l n = ∑_{i<n} lⁱ/i!` and `log y ≤ l` from `y ≤ certExpP l n`;
* `certCubicInt`: exact integral of a product of three affine factors;
* the `G`-table checker for `∫₂ˣ log(t-1)/t`.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral Finset

/-! ## Exponential partial sums -/

/-- `∑_{i<n} lⁱ/i!`. -/
def certExpP {K : Type*} [Field K] (l : K) : ℕ → K
  | 0 => 0
  | n + 1 => certExpP l n + l ^ n / (n.factorial : K)

theorem certExpP_cast (l : ℚ) (n : ℕ) : ((certExpP l n : ℚ) : ℝ) = certExpP (l : ℝ) n := by
  induction n with
  | zero => simp [certExpP]
  | succ n ih => simp [certExpP, ih]

theorem certExpP_eq_sum (l : ℝ) (n : ℕ) : certExpP l n = ∑ i ∈ range n, l ^ i / i.factorial := by
  induction n with
  | zero => simp [certExpP]
  | succ n ih => rw [certExpP, ih, sum_range_succ]

theorem cert_log_le {y l : ℝ} (hy : 0 < y) (hl : 0 ≤ l) (n : ℕ) (h : y ≤ certExpP l n) :
    Real.log y ≤ l := by
  rw [certExpP_eq_sum] at h
  have := h.trans (Real.sum_le_exp_of_nonneg hl n)
  calc Real.log y ≤ Real.log (Real.exp l) := Real.log_le_log hy this
    _ = l := Real.log_exp l

/-! ## Integral of a product of three affine factors -/

/-- `∫ₚ^q (a₀+a₁x)(b₀+b₁x)(e₀+e₁x) dx`. -/
def certCubicInt {K : Type*} [Field K] (a0 a1 b0 b1 e0 e1 p q : K) : K :=
  a0 * b0 * e0 * (q - p) + (a0 * b0 * e1 + a0 * b1 * e0 + a1 * b0 * e0) * (q ^ 2 - p ^ 2) / 2 +
    (a0 * b1 * e1 + a1 * b0 * e1 + a1 * b1 * e0) * (q ^ 3 - p ^ 3) / 3 +
    a1 * b1 * e1 * (q ^ 4 - p ^ 4) / 4

theorem certCubicInt_cast (a0 a1 b0 b1 e0 e1 p q : ℚ) :
    ((certCubicInt a0 a1 b0 b1 e0 e1 p q : ℚ) : ℝ) =
      certCubicInt (a0 : ℝ) a1 b0 b1 e0 e1 p q := by
  simp [certCubicInt]

theorem certCubicInt_eq (a0 a1 b0 b1 e0 e1 p q : ℝ) :
    ∫ x in p..q, (a0 + a1 * x) * (b0 + b1 * x) * (e0 + e1 * x) =
      certCubicInt a0 a1 b0 b1 e0 e1 p q := by
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℝ, k0 = a0 * b0 * e0 := ⟨_, rfl⟩
  obtain ⟨k1, hk1⟩ : ∃ k1 : ℝ, k1 = a0 * b0 * e1 + a0 * b1 * e0 + a1 * b0 * e0 := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ k2 : ℝ, k2 = a0 * b1 * e1 + a1 * b0 * e1 + a1 * b1 * e0 := ⟨_, rfl⟩
  obtain ⟨k3, hk3⟩ : ∃ k3 : ℝ, k3 = a1 * b1 * e1 := ⟨_, rfl⟩
  let F : ℝ → ℝ := fun x => k0 * x + k1 * x ^ 2 / 2 + k2 * x ^ 3 / 3 + k3 * x ^ 4 / 4
  have hF : ∀ x ∈ uIcc p q, HasDerivAt F ((a0 + a1 * x) * (b0 + b1 * x) * (e0 + e1 * x)) x := by
    intro x _
    have h := ((((hasDerivAt_id' x).const_mul k0).add
      (((hasDerivAt_pow 2 x).const_mul k1).div_const 2)).add
      (((hasDerivAt_pow 3 x).const_mul k2).div_const 3)).add
      (((hasDerivAt_pow 4 x).const_mul k3).div_const 4)
    refine h.congr_deriv ?_
    subst hk0 hk1 hk2 hk3; push_cast; ring
  rw [integral_eq_sub_of_hasDerivAt hF (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [F, certCubicInt]; subst hk0 hk1 hk2 hk3
  ring

/-! ## The `G`-table: upper bounds for `∫₂ˣ profileLower` -/

/-- Tangent-chord bound for `∫ₚ^q log(x-1)/x`, tangent of `log` at `c = (p+q)/2`,
`l ≥ log(c-1)`, chord of `1/x`. -/
def certGCell {K : Type*} [Field K] (p q l : K) : K :=
  certCubicInt (l - (p + q) / 2 / ((p + q) / 2 - 1)) (1 / ((p + q) / 2 - 1))
    ((p + q) / (p * q)) (-1 / (p * q)) 1 0 p q

theorem certGCell_cast (p q l : ℚ) :
    ((certGCell p q l : ℚ) : ℝ) = certGCell (p : ℝ) q l := by
  simp [certGCell, certCubicInt]

/-- Number of exponential terms used for log certificates. -/
def certExpN : ℕ := 16

/-- One `G`-cell check. -/
def certGOk (p g q l g' : ℚ) : Bool :=
  decide (2 ≤ p ∧ p < q ∧ q ≤ 4 ∧ 0 ≤ l ∧ (p + q) / 2 - 1 ≤ certExpP l certExpN ∧
    g + certGCell p q l ≤ g')

/-- Chain check of the `G`-table, cells `(q, l, g)` following the node `(p, g)`. -/
def certGCheck : ℚ → ℚ → List (ℚ × ℚ × ℚ) → Bool
  | _, _, [] => true
  | p, g, (q, l, g') :: rest => certGOk p g q l g' && certGCheck q g' rest

theorem cert_one_div_le_chord {w w0 w1 : ℝ} (h0 : 0 < w0) (h1 : 0 < w1)
    (hw : (w - w0) * (w - w1) ≤ 0) (hwpos : 0 < w) :
    1 / w ≤ (w0 + w1 - w) / (w0 * w1) := by
  rw [div_le_div_iff₀ hwpos (mul_pos h0 h1)]
  nlinarith

theorem cert_gcell_pointwise {p q l x : ℝ} (hp : 2 ≤ p) (hpq : p < q) (hq : q ≤ 4)
    (hl : Real.log ((p + q) / 2 - 1) ≤ l) (hx : x ∈ Icc p q) :
    profileLower x ≤ (l - (p + q) / 2 / ((p + q) / 2 - 1) + 1 / ((p + q) / 2 - 1) * x) *
      ((p + q) / (p * q) + -1 / (p * q) * x) * (1 + 0 * x) := by
  obtain ⟨hx1, hx2⟩ := hx
  rw [cert_profileLower_eq (by linarith) (by linarith)]
  set c := (p + q) / 2 with hc
  have hc1 : 0 < c - 1 := by rw [hc]; linarith
  have hx0 : 0 < x - 1 := by linarith
  have hlog0 : 0 ≤ Real.log (x - 1) := Real.log_nonneg (by linarith)
  have htan : Real.log (x - 1) ≤ l - c / (c - 1) + 1 / (c - 1) * x := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx0 hc1)
    rw [Real.log_div hx0.ne' hc1.ne'] at h
    have : (x - 1) / (c - 1) - 1 = -c / (c - 1) + 1 / (c - 1) * x := by
      field_simp; ring
    rw [this] at h
    have : l - c / (c - 1) = l + -c / (c - 1) := by ring
    linarith
  have hchord : 1 / x ≤ (p + q) / (p * q) + -1 / (p * q) * x := by
    have h := cert_one_div_le_chord (w := x) (by linarith : 0 < p) (by linarith : 0 < q)
      (by nlinarith) (by linarith)
    have hpq0 : 0 < p * q := by nlinarith
    have : (p + q - x) / (p * q) = (p + q) / (p * q) + -1 / (p * q) * x := by
      field_simp; ring
    linarith
  rw [div_eq_mul_one_div, zero_mul, add_zero, mul_one]
  exact mul_le_mul htan hchord ((one_div_pos.2 (by linarith : (0:ℝ) < x)).le) (hlog0.trans htan)

theorem cert_intervalIntegrable_profileLower {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable profileLower volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply cert_continuousOn_profileLower.mono
  intro x hx
  rcases le_total a b with h | h
  · rw [uIcc_of_le h] at hx; exact lt_of_lt_of_le ha hx.1
  · rw [uIcc_of_ge h] at hx; exact lt_of_lt_of_le hb hx.1

theorem cert_gcell_integral {p q l : ℝ} (hp : 2 ≤ p) (hpq : p < q) (hq : q ≤ 4)
    (hl : Real.log ((p + q) / 2 - 1) ≤ l) :
    ∫ x in p..q, profileLower x ≤ certGCell p q l := by
  unfold certGCell
  rw [← certCubicInt_eq]
  apply intervalIntegral.integral_mono_on hpq.le
    (cert_intervalIntegrable_profileLower (by linarith) (by linarith))
    (by apply Continuous.intervalIntegrable; fun_prop)
  intro x hx
  exact cert_gcell_pointwise hp hpq hq hl hx

theorem certGCheck_sound : ∀ (L : List (ℚ × ℚ × ℚ)) (p g : ℚ),
    certGCheck p g L = true → (∫ x in (2:ℝ)..p, profileLower x) ≤ g → 2 ≤ p →
    ∀ e ∈ L, 2 ≤ (e.1 : ℝ) ∧ (e.1 : ℝ) ≤ 4 ∧
      (∫ x in (2:ℝ)..e.1, profileLower x) ≤ e.2.2
  | [], _, _, _, _, _, e, he => by simp at he
  | (q, l, g') :: rest, p, g, hc, hg, hp2, e, he => by
    simp only [certGCheck, Bool.and_eq_true, certGOk, decide_eq_true_eq] at hc
    obtain ⟨⟨h2p, hpq, hq4, hl0, hexp, hstep⟩, hrest⟩ := hc
    have hpR : (2:ℝ) ≤ p := by exact_mod_cast h2p
    have hpqR : (p:ℝ) < q := by exact_mod_cast hpq
    have hq4R : (q:ℝ) ≤ 4 := by exact_mod_cast hq4
    have hlogR : Real.log (((p:ℝ) + q) / 2 - 1) ≤ l := by
      apply cert_log_le (by linarith) (by exact_mod_cast hl0) certExpN
      rw [← certExpP_cast]; exact_mod_cast hexp
    have hstepR : (g:ℝ) + certGCell (p:ℝ) q l ≤ g' := by
      rw [← certGCell_cast]; exact_mod_cast hstep
    have hint : (∫ x in (2:ℝ)..q, profileLower x) ≤ g' := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (cert_intervalIntegrable_profileLower (a := 2) (b := p) (by norm_num) (by linarith))
        (cert_intervalIntegrable_profileLower (a := p) (b := q) (by linarith) (by linarith))]
      linarith [cert_gcell_integral hpR hpqR hq4R hlogR]
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨by simp; linarith, by simpa using hq4R, hint⟩
    · exact certGCheck_sound rest q g' hrest hint (by exact_mod_cast hpR.trans hpqR.le) e he

end Goldbach1745928.V7.Weight
