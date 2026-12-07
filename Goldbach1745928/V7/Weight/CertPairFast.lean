import Goldbach1745928.V7.Weight.CertPair

/-!
# Fast (separable) cell evaluation for the pair certificates

On a cell the lower bound is `4/α · τ₀(x) · h(s(x,y)) · τ₁(y)` with `h(s) = L(s) τ(s)` quadratic,
`s = σ₀ + σ₁ x + σ₂ y`. Writing `h(s(x,y)) = U₀(x) + U₁(x) y + U₂ y²`, the `y`-integral over
`[p₁,q₁]` is `U₀ M₀ + U₁ M₁ + U₂ M₂` with the moments `Mⱼ = ∫ yʲ τ₁(y) dy`.
Each cell adds three numbers `(e₀,e₁,e₂)` to its strip.
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

/-- `∫ₚ^q yʲ (t₀ + t₁ y) dy`. -/
def certMom {K : Type*} [Field K] (t0 t1 p q : K) (j : ℕ) : K :=
  t0 * (q ^ (j + 1) - p ^ (j + 1)) / (j + 1) + t1 * (q ^ (j + 2) - p ^ (j + 2)) / (j + 2)

theorem certMom_cast (t0 t1 p q : ℚ) (j : ℕ) :
    ((certMom t0 t1 p q j : ℚ) : ℝ) = certMom (t0 : ℝ) t1 p q j := by
  simp [certMom]

theorem certMom_eq (t0 t1 p q : ℝ) (j : ℕ) :
    ∫ y in p..q, y ^ j * (t0 + t1 * y) = certMom t0 t1 p q j := by
  have : (fun y : ℝ => y ^ j * (t0 + t1 * y)) = fun y => t0 * y ^ j + t1 * y ^ (j + 1) := by
    funext y; ring
  rw [this, intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  unfold certMom
  push_cast
  ring

theorem cert_quad_aff_integral (U0 U1 U2 t0 t1 p q : ℝ) :
    ∫ y in p..q, (U0 + U1 * y + U2 * y ^ 2) * (t0 + t1 * y) =
      U0 * certMom t0 t1 p q 0 + U1 * certMom t0 t1 p q 1 + U2 * certMom t0 t1 p q 2 := by
  rw [← certMom_eq, ← certMom_eq, ← certMom_eq, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    ← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop)]
  congr 1; funext y; ring

/-- Coefficients `(c₀₀,c₁₀,c₀₁,c₂₀,c₁₁,c₀₂)` of `h(s(x,y))`. -/
def certCoef (c d p0 q0 p1 q1 : ℚ) : Option CertLog → ℚ × ℚ × ℚ × ℚ × ℚ × ℚ
  | none => (0, 0, 0, 0, 0, 0)
  | some (A, lA, B, lB) =>
    let smin := certSmin c d q0 q1
    let smax := certSmin c d p0 p1
    let m := (smin + smax) / 2
    let kap := (lB - lA) / (B - A)
    let l0 := lA - kap * A
    let h0 := l0 * (2 / m)
    let h1 := kap * (2 / m) - l0 / m ^ 2
    let h2 := -kap / m ^ 2
    let σ0 := c / (9 / 100)
    let σ1 := -d / (9 / 100)
    let σ2 := -1 / (9 / 100)
    (h0 + h1 * σ0 + h2 * σ0 ^ 2, h1 * σ1 + 2 * h2 * σ0 * σ1, h1 * σ2 + 2 * h2 * σ0 * σ2,
      h2 * σ1 ^ 2, 2 * h2 * σ1 * σ2, h2 * σ2 ^ 2)

/-- The real lower bound of a cell, `4/α τ₀(x) (U₀ + U₁ y + U₂ y²) τ₁(y)`. -/
noncomputable def certCellLB (C : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) (p0 q0 p1 q1 x y : ℝ) : ℝ :=
  4 / (9 / 100) * (2 / ((p0 + q0) / 2) + -1 / ((p0 + q0) / 2) ^ 2 * x) *
    (((C.1 : ℝ) + C.2.1 * x + C.2.2.2.1 * x ^ 2) + (C.2.2.1 + C.2.2.2.2.1 * x) * y +
      C.2.2.2.2.2 * y ^ 2) * (2 / ((p1 + q1) / 2) + -1 / ((p1 + q1) / 2) ^ 2 * y)

theorem certCellLB_eq_eval {c d p0 q0 p1 q1 : ℚ} (dat : Option CertLog) (x y : ℝ) :
    certCellLB (certCoef c d p0 q0 p1 q1 dat) p0 q0 p1 q1 x y =
      CPoly.eval (certCellP c d p0 q0 p1 q1 dat) x y := by
  rcases dat with _ | ⟨A, lA, B, lB⟩
  · simp [certCellLB, certCoef, certCellP, CPoly.eval]
  · simp only [certCellLB, certCoef, certCellP, CPoly.eval_mul, CPoly.eval_aff, certSmin,
      CPoly.eval_cons, CPoly.eval_nil]
    push_cast
    ring

theorem certCellLB_sound {c d p0 q0 p1 q1 : ℚ} {dat : Option CertLog}
    (h : certPCellOk c d p0 q0 p1 q1 dat = true) {x y : ℝ}
    (hx : x ∈ Icc (p0 : ℝ) q0) (hy : y ∈ Icc (p1 : ℝ) q1) :
    certCellLB (certCoef c d p0 q0 p1 q1 dat) p0 q0 p1 q1 x y ≤ certK c d x y := by
  rw [certCellLB_eq_eval]; exact certCell_sound h hx hy

/-- The three strip coefficients contributed by a cell. -/
def certCellE (c d p0 q0 p1 q1 : ℚ) (dat : Option CertLog) : ℚ × ℚ × ℚ :=
  let C := certCoef c d p0 q0 p1 q1 dat
  let m1 := (p1 + q1) / 2
  let M0 := certMom (2 / m1) (-1 / m1 ^ 2) p1 q1 0
  let M1 := certMom (2 / m1) (-1 / m1 ^ 2) p1 q1 1
  let M2 := certMom (2 / m1) (-1 / m1 ^ 2) p1 q1 2
  (C.1 * M0 + C.2.2.1 * M1 + C.2.2.2.2.2 * M2, C.2.1 * M0 + C.2.2.2.2.1 * M1, C.2.2.2.1 * M0)

/-- Strip polynomial value `4/α τ₀(x) (E₀ + E₁ x + E₂ x²)`. -/
noncomputable def certStripLB (E : ℚ × ℚ × ℚ) (p0 q0 x : ℝ) : ℝ :=
  4 / (9 / 100) * (2 / ((p0 + q0) / 2) + -1 / ((p0 + q0) / 2) ^ 2 * x) *
    ((E.1 : ℝ) + E.2.1 * x + E.2.2 * x ^ 2)

theorem certCellE_integral {c d p0 q0 p1 q1 : ℚ} (dat : Option CertLog) (x : ℝ) :
    ∫ y in (p1:ℝ)..(q1:ℝ), certCellLB (certCoef c d p0 q0 p1 q1 dat) p0 q0 p1 q1 x y =
      certStripLB (certCellE c d p0 q0 p1 q1 dat) p0 q0 x := by
  set C := certCoef c d p0 q0 p1 q1 dat
  set t0 : ℚ := 2 / ((p1 + q1) / 2) with ht0
  set t1 : ℚ := -1 / ((p1 + q1) / 2) ^ 2 with ht1
  have hf : (fun y => certCellLB C p0 q0 p1 q1 x y) = fun y =>
      4 / (9 / 100) * (2 / (((p0:ℝ) + q0) / 2) + -1 / (((p0:ℝ) + q0) / 2) ^ 2 * x) *
        ((((C.1 : ℝ) + C.2.1 * x + C.2.2.2.1 * x ^ 2) + (C.2.2.1 + C.2.2.2.2.1 * x) * y +
          C.2.2.2.2.2 * y ^ 2) * ((t0:ℝ) + (t1:ℝ) * y)) := by
    funext y; unfold certCellLB; rw [ht0, ht1]; push_cast; ring
  rw [hf, intervalIntegral.integral_const_mul, cert_quad_aff_integral]
  have hE : certCellE c d p0 q0 p1 q1 dat =
      (C.1 * certMom t0 t1 p1 q1 0 + C.2.2.1 * certMom t0 t1 p1 q1 1 +
        C.2.2.2.2.2 * certMom t0 t1 p1 q1 2,
       C.2.1 * certMom t0 t1 p1 q1 0 + C.2.2.2.2.1 * certMom t0 t1 p1 q1 1,
       C.2.2.2.1 * certMom t0 t1 p1 q1 0) := rfl
  rw [hE]
  unfold certStripLB
  simp only [Rat.cast_add, Rat.cast_mul, certMom_cast]
  ring

theorem certStripLB_add (E E' : ℚ × ℚ × ℚ) (p0 q0 x : ℝ) :
    certStripLB (E.1 + E'.1, E.2.1 + E'.2.1, E.2.2 + E'.2.2) p0 q0 x =
      certStripLB E p0 q0 x + certStripLB E' p0 q0 x := by
  unfold certStripLB; push_cast; ring

theorem certStripLB_zero (p0 q0 x : ℝ) : certStripLB (0, 0, 0) p0 q0 x = 0 := by
  simp [certStripLB]

/-! ## Fast `y`-chain -/

def certYE (c d p0 q0 : ℚ) : ℚ → List (ℚ × Option CertLog) → ℚ × ℚ × ℚ
  | _, [] => (0, 0, 0)
  | p1, (q1, dat) :: rest =>
    let E := certCellE c d p0 q0 p1 q1 dat
    let E' := certYE c d p0 q0 q1 rest
    (E.1 + E'.1, E.2.1 + E'.2.1, E.2.2 + E'.2.2)

theorem certYE_sound {c d p0 q0 : ℚ} {x : ℝ} (hx : x ∈ Icc (p0:ℝ) q0) (hx0 : 0 < x) :
    ∀ (L : List (ℚ × Option CertLog)) (p1 : ℚ), certYOk c d p0 q0 p1 L = true → 0 < p1 →
      certStripLB (certYE c d p0 q0 p1 L) p0 q0 x ≤
        ∫ y in (p1:ℝ)..(certYLast p1 L : ℝ), certK c d x y
  | [], p1, _, _ => by simp [certYE, certYLast, certStripLB_zero]
  | (q1, dat) :: rest, p1, h, hp1 => by
    simp only [certYOk, Bool.and_eq_true] at h
    obtain ⟨hcell, hrest⟩ := h
    obtain ⟨-, -, -, hpq1⟩ := certPCellOk_pos hcell
    have ih := certYE_sound hx hx0 rest q1 hrest (hp1.trans hpq1)
    have hlast := (certYOk_sound (c := c) (d := d) hx hx0 rest q1 hrest (hp1.trans hpq1)).2
    simp only [certYE, certYLast]
    rw [certStripLB_add]
    have hp1R : (0:ℝ) < p1 := by exact_mod_cast hp1
    have hpq1R : (p1:ℝ) < q1 := by exact_mod_cast hpq1
    have hlastR : (q1:ℝ) ≤ certYLast q1 rest := by exact_mod_cast hlast
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (certK_intervalIntegrable_y hx0 hp1R (hp1R.trans hpq1R))
      (certK_intervalIntegrable_y hx0 (hp1R.trans hpq1R) (by linarith))]
    have hc : certStripLB (certCellE c d p0 q0 p1 q1 dat) p0 q0 x ≤
        ∫ y in (p1:ℝ)..(q1:ℝ), certK c d x y := by
      rw [← certCellE_integral]
      apply intervalIntegral.integral_mono_on hpq1R.le _
        (certK_intervalIntegrable_y hx0 hp1R (hp1R.trans hpq1R))
      · intro y hy; exact certCellLB_sound hcell hx hy
      · apply Continuous.intervalIntegrable; unfold certCellLB; fun_prop
    linarith

/-! ## Fast diagonal cell -/

def certUPoly (C : ℚ × ℚ × ℚ × ℚ × ℚ × ℚ) : CPoly :=
  [(C.1, 0, 0), (C.2.1, 1, 0), (C.2.2.2.1, 2, 0), (C.2.2.1, 0, 1), (C.2.2.2.2.1, 1, 1),
    (C.2.2.2.2.2, 0, 2)]

def certDiagX (c d p0 q0 : ℚ) (dat : Option CertLog) : CPoly :=
  CPoly.intYDiag (CPoly.mul (certUPoly (certCoef c d p0 q0 p0 q0 dat))
    (CPoly.aff (2 / ((p0 + q0) / 2)) 0 (-1 / ((p0 + q0) / 2) ^ 2))) p0

theorem certDiagX_sound {c d p0 q0 : ℚ} {dat : Option CertLog}
    (h : certPCellOk c d p0 q0 p0 q0 dat = true) {x : ℝ} (hx : x ∈ Icc (p0:ℝ) q0) :
    4 / (9 / 100) * (2 / (((p0:ℝ) + q0) / 2) + -1 / (((p0:ℝ) + q0) / 2) ^ 2 * x) *
        CPoly.eval (certDiagX c d p0 q0 dat) x 1 ≤ ∫ y in (p0:ℝ)..x, certK c d x y := by
  obtain ⟨hp0, -, -, -⟩ := certPCellOk_pos h
  have hp0R : (0:ℝ) < p0 := by exact_mod_cast hp0
  have hx0 : 0 < x := lt_of_lt_of_le hp0R hx.1
  unfold certDiagX
  rw [← CPoly.integral_intYDiag, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hx.1 _ (certK_intervalIntegrable_y hx0 hp0R hx0)
  · intro y hy
    have hb := certCellLB_sound h hx ⟨hy.1, hy.2.trans hx.2⟩
    refine le_of_eq_of_le ?_ hb
    simp only [CPoly.eval_mul, CPoly.eval_aff, certUPoly, CPoly.eval_cons, CPoly.eval_nil,
      certCellLB]
    push_cast
    ring
  · apply Continuous.intervalIntegrable
    exact continuous_const.mul (CPoly.continuous_eval_y _ x)

/-! ## Fast strips and `x`-chain -/

def certStripX (c d : ℚ) (diag : Bool) (ys p0 : ℚ) (S : CertStrip) : CPoly :=
  let E := certYE c d p0 S.1 ys S.2.1
  CPoly.mul (CPoly.mul [(4 / (9 / 100), 0, 0)]
      (CPoly.aff (2 / ((p0 + S.1) / 2)) (-1 / ((p0 + S.1) / 2) ^ 2) 0))
    ([(E.1, 0, 0), (E.2.1, 1, 0), (E.2.2, 2, 0)] ++
      (if diag then certDiagX c d p0 S.1 S.2.2 else []))

theorem certStripX_sound {c d : ℚ} {diag : Bool} {ys ye p0 : ℚ} {S : CertStrip}
    (h : certStripOk c d diag ys ye p0 S = true) (hp0 : 0 < p0) {x : ℝ}
    (hx : x ∈ Icc (p0:ℝ) S.1) :
    CPoly.eval (certStripX c d diag ys p0 S) x 1 ≤ certInner c d diag ys ye x := by
  simp only [certStripOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hY, hys, -⟩, hmode⟩ := h
  have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast hp0) hx.1
  have hy := certYE_sound hx hx0 S.2.1 ys hY hys
  have hsplit : CPoly.eval (certStripX c d diag ys p0 S) x 1 =
      certStripLB (certYE c d p0 S.1 ys S.2.1) p0 S.1 x +
        4 / (9 / 100) * (2 / (((p0:ℝ) + S.1) / 2) + -1 / (((p0:ℝ) + S.1) / 2) ^ 2 * x) *
          CPoly.eval (if diag then certDiagX c d p0 S.1 S.2.2 else []) x 1 := by
    simp only [certStripX, CPoly.eval_mul, CPoly.eval_aff, CPoly.eval_append, CPoly.eval_cons,
      CPoly.eval_nil, certStripLB]
    push_cast
    ring
  rw [hsplit]
  unfold certInner
  cases diag
  · simp only [if_false, Bool.false_eq_true, decide_eq_true_eq] at hmode ⊢
    rw [hmode] at hy
    simp [CPoly.eval_nil]
    exact hy
  · simp only [if_true, Bool.and_eq_true, decide_eq_true_eq] at hmode ⊢
    obtain ⟨hl, hdg⟩ := hmode
    rw [hl] at hy
    have hd := certDiagX_sound hdg hx
    have hysR : (0:ℝ) < ys := by exact_mod_cast hys
    have hp0R : (0:ℝ) < p0 := by exact_mod_cast hp0
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (certK_intervalIntegrable_y hx0 hysR hp0R) (certK_intervalIntegrable_y hx0 hp0R hx0)]
    linarith

def certXSumF (c d : ℚ) (diag : Bool) (ys : ℚ) : ℚ → List CertStrip → ℚ
  | _, [] => 0
  | p0, S :: rest => CPoly.intX (certStripX c d diag ys p0 S) p0 S.1 +
      certXSumF c d diag ys S.1 rest

theorem certXOkF_sound {c d : ℚ} {diag : Bool} {ys ye : ℚ} :
    ∀ (L : List CertStrip) (p0 : ℚ), certXOk c d diag ys ye p0 L = true → 0 < p0 →
      IntervalIntegrable (certInner c d diag ys ye) volume p0 (certXLast p0 L) →
      ((certXSumF c d diag ys p0 L : ℚ) : ℝ) ≤
        ∫ x in (p0:ℝ)..(certXLast p0 L : ℝ), certInner c d diag ys ye x
  | [], p0, _, _, _ => by simp [certXSumF, certXLast]
  | S :: rest, p0, h, hp0, hint => by
    simp only [certXOk, Bool.and_eq_true] at h
    obtain ⟨hS, hrest⟩ := h
    have hpq : p0 < S.1 := by
      simp only [certStripOk, Bool.and_eq_true, decide_eq_true_eq] at hS; exact hS.1.2.2
    have hpqR : (p0:ℝ) < S.1 := by exact_mod_cast hpq
    simp only [certXLast] at hint ⊢
    have hlast : S.1 ≤ certXLast S.1 rest := certXLast_ge rest S.1 hrest
    have hlastR : (S.1:ℝ) ≤ certXLast S.1 rest := by exact_mod_cast hlast
    have hint1 : IntervalIntegrable (certInner c d diag ys ye) volume p0 S.1 :=
      hint.mono_set (by
        rw [uIcc_of_le hpqR.le, uIcc_of_le (hpqR.le.trans hlastR)]
        exact Icc_subset_Icc le_rfl hlastR)
    have hint2 : IntervalIntegrable (certInner c d diag ys ye) volume S.1
        (certXLast S.1 rest) :=
      hint.mono_set (by
        rw [uIcc_of_le hlastR, uIcc_of_le (hpqR.le.trans hlastR)]
        exact Icc_subset_Icc hpqR.le le_rfl)
    have ih := certXOkF_sound rest S.1 hrest (hp0.trans hpq) hint2
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    simp only [certXSumF]
    push_cast
    have hc : (CPoly.intX (certStripX c d diag ys p0 S) p0 S.1 : ℝ) ≤
        ∫ x in (p0:ℝ)..(S.1:ℝ), certInner c d diag ys ye x := by
      rw [← CPoly.integral_intX]
      apply intervalIntegral.integral_mono_on hpqR.le
        ((CPoly.continuous_eval_x _ 1).intervalIntegrable _ _) hint1
      intro x hx
      exact certStripX_sound hS hp0 hx
    linarith

/-- Full (fast) pair check. -/
def certPairCheckF (c d : ℚ) (diag : Bool) (ys ye x0 : ℚ) (L : List CertStrip)
    (x1 target : ℚ) : Bool :=
  certXOk c d diag ys ye x0 L && decide (0 < x0 ∧ certXLast x0 L = x1 ∧
    target ≤ certXSumF c d diag ys x0 L)

theorem certPairCheckF_sound {c d : ℚ} {diag : Bool} {ys ye x0 x1 target : ℚ}
    {L : List CertStrip} (h : certPairCheckF c d diag ys ye x0 L x1 target = true)
    (hint : IntervalIntegrable (certInner c d diag ys ye) volume x0 x1) :
    (target : ℝ) ≤ ∫ x in (x0:ℝ)..(x1:ℝ), certInner c d diag ys ye x := by
  simp only [certPairCheckF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hok, hx0, hlast, ht⟩ := h
  rw [← hlast] at hint ⊢
  have h1 := certXOkF_sound L x0 hok hx0 hint
  have : (target:ℝ) ≤ certXSumF c d diag ys x0 L := by exact_mod_cast ht
  linarith

end Goldbach1745928.V7.Weight
