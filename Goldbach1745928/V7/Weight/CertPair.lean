import Goldbach1745928.V7.Weight.CertPoly

/-!
# Pair lower certificates (`S₁₀`, `S_BB`): cell bounds and chain checkers

Integrand `k(x,y) = 4 𝒻(s)/(α x y)`, `s = (c - d x - y)/α`. On a cell `[p₀,q₀]×[p₁,q₁]`:
`𝒻(s) ≥ L(s) τ(s)` with `L` the chord of (lower bounds of) `log(s-1)` on `[A,B]` and `τ` the
tangent of `1/s` at the midpoint of the `s`-range; `1/x ≥ τ₀(x)`, `1/y ≥ τ₁(y)` (tangents).
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

/-! ## Profile facts on all of `ℝ` -/

theorem cert_profileLower_nonneg' (x : ℝ) : 0 ≤ profileLower x := by
  rcases le_or_gt x 2 with h | h
  · rw [cert_profileLower_of_le_two h]
  · exact cert_profileLower_nonneg (by linarith)

theorem cert_profileLower_mono' {x y : ℝ} (hxy : x ≤ y) (hy : y ≤ 4) :
    profileLower x ≤ profileLower y := by
  rcases le_or_gt x 2 with h | h
  · rw [cert_profileLower_of_le_two h]; exact cert_profileLower_nonneg' y
  · exact cert_profileLower_mono (by linarith) hxy hy

theorem cert_continuous_profileLower : Continuous profileLower := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_or_ge x 1 with h | h
  · have : profileLower =ᶠ[nhds x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact cert_profileLower_of_le_two (by linarith [show y < 1 from hy])
    exact (continuousAt_const).congr this.symm
  · exact cert_continuousOn_profileLower.continuousAt (Ioi_mem_nhds (by linarith))

/-! ## Log lower bounds -/

/-- Upper bound for `exp x` on `[0,1]` (`Real.exp_bound'`). -/
def certExpU {K : Type*} [Field K] (x : K) (n : ℕ) : K :=
  certExpP x n + x ^ n * (n + 1) / (n.factorial * n)

def certExpUN : ℕ := 12

/-- `l ≤ log y` certificate. -/
def certLogLowOk (y l : ℚ) : Bool :=
  decide ((l ≤ 0 ∧ 1 ≤ y) ∨ (0 ≤ l ∧ l ≤ 2 ∧ certExpU (l / 2) certExpUN ^ 2 ≤ y))

theorem certLogLowOk_sound {y l : ℚ} (h : certLogLowOk y l = true) :
    (l : ℝ) ≤ Real.log y := by
  simp only [certLogLowOk, decide_eq_true_eq] at h
  rcases h with ⟨hl, hy⟩ | ⟨hl0, hl2, he⟩
  · have : (0:ℝ) ≤ Real.log y := Real.log_nonneg (by exact_mod_cast hy)
    have : (l:ℝ) ≤ 0 := by exact_mod_cast hl
    linarith
  · have hl0R : (0:ℝ) ≤ l := by exact_mod_cast hl0
    have hl2R : (l:ℝ) ≤ 2 := by exact_mod_cast hl2
    have hx0 : (0:ℝ) ≤ (l:ℝ) / 2 := by linarith
    have hx1 : (l:ℝ) / 2 ≤ 1 := by linarith
    have hb := Real.exp_bound' hx0 hx1 (n := certExpUN) (by norm_num [certExpUN])
    have hU : Real.exp ((l:ℝ) / 2) ≤ certExpU ((l:ℝ) / 2) certExpUN := by
      unfold certExpU; rw [certExpP_eq_sum]; exact hb
    have hcast : ((certExpU (l / 2) certExpUN : ℚ) : ℝ) = certExpU ((l:ℝ) / 2) certExpUN := by
      simp [certExpU, certExpP_cast]
    have hyR : (certExpU ((l:ℝ) / 2) certExpUN) ^ 2 ≤ (y:ℝ) := by
      rw [← hcast]; exact_mod_cast he
    have hpos : 0 < Real.exp ((l:ℝ) / 2) := Real.exp_pos _
    have hsq : Real.exp (l:ℝ) ≤ y := by
      have : Real.exp (l:ℝ) = Real.exp ((l:ℝ) / 2) ^ 2 := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [this]
      exact (pow_le_pow_left₀ hpos.le hU 2).trans hyR
    have hy0 : (0:ℝ) < y := lt_of_lt_of_le (Real.exp_pos _) hsq
    rw [← Real.log_exp (l:ℝ)]
    exact Real.log_le_log (Real.exp_pos _) hsq

/-! ## The one-variable bound `𝒻(s) ≥ L(s) τ(s)` -/

theorem cert_flow {A B lA lB smin smax s : ℝ} (hA : 2 ≤ A) (hAB : A < B) (hB : B ≤ 4)
    (hlA : lA ≤ Real.log (A - 1)) (hlB : lB ≤ Real.log (B - 1)) (hll : lA ≤ lB)
    (hsmin : 0 < smin) (hs1 : smin ≤ s) (hs2 : s ≤ smax) (hsB : smax ≤ B)
    (hcase : A ≤ smin ∨ lA ≤ 0) :
    (lA + (lB - lA) / (B - A) * (s - A)) *
      (2 / ((smin + smax) / 2) - s / ((smin + smax) / 2) ^ 2) ≤ profileLower s := by
  set m := (smin + smax) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  have hs0 : 0 < s := by linarith
  have hBA : 0 < B - A := by linarith
  have hkap : 0 ≤ (lB - lA) / (B - A) := div_nonneg (by linarith) hBA.le
  have htau0 : 0 ≤ 2 / m - s / m ^ 2 := by
    have : 2 / m - s / m ^ 2 = (2 * m - s) / m ^ 2 := by field_simp
    rw [this]; apply div_nonneg _ (by positivity); rw [hm]; linarith
  have htau : 2 / m - s / m ^ 2 ≤ 1 / s := by
    have : 1 / s - (2 / m - s / m ^ 2) = (s - m) ^ 2 / (s * m ^ 2) := by field_simp; ring
    have : 0 ≤ (s - m) ^ 2 / (s * m ^ 2) := by positivity
    linarith
  set L := lA + (lB - lA) / (B - A) * (s - A) with hL
  have hf0 := cert_profileLower_nonneg' s
  rcases le_or_gt L 0 with hL0 | hL0
  · exact (mul_nonpos_of_nonpos_of_nonneg hL0 htau0).trans hf0
  -- `L > 0`: then `s ≥ A`
  have hsA : A ≤ s := by
    by_contra hlt
    rw [not_le] at hlt
    rcases hcase with h | h
    · linarith
    · have : (lB - lA) / (B - A) * (s - A) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hkap (by linarith)
      linarith
  have hlog : L ≤ Real.log (s - 1) := by
    -- concavity of `log` on `(0, ∞)`
    have hθ : (B - s) / (B - A) + (s - A) / (B - A) = 1 := by field_simp; ring
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (show A - 1 ∈ Ioi (0:ℝ) by simp; linarith)
      (show B - 1 ∈ Ioi (0:ℝ) by simp; linarith)
      (div_nonneg (by linarith : (0:ℝ) ≤ B - s) hBA.le)
      (div_nonneg (by linarith : (0:ℝ) ≤ s - A) hBA.le) hθ
    simp only [smul_eq_mul] at hconc
    have hpt : (B - s) / (B - A) * (A - 1) + (s - A) / (B - A) * (B - 1) = s - 1 := by
      field_simp; ring
    rw [hpt] at hconc
    have hLe : L = (B - s) / (B - A) * lA + (s - A) / (B - A) * lB := by
      rw [hL]; field_simp; ring
    rw [hLe]
    have h1 : (B - s) / (B - A) * lA ≤ (B - s) / (B - A) * Real.log (A - 1) :=
      mul_le_mul_of_nonneg_left hlA (div_nonneg (by linarith) hBA.le)
    have h2 : (s - A) / (B - A) * lB ≤ (s - A) / (B - A) * Real.log (B - 1) :=
      mul_le_mul_of_nonneg_left hlB (div_nonneg (by linarith) hBA.le)
    linarith
  rw [cert_profileLower_eq (by linarith) (by linarith)]
  calc L * (2 / m - s / m ^ 2) ≤ Real.log (s - 1) * (1 / s) :=
        mul_le_mul hlog htau htau0 (hL0.le.trans hlog)
    _ = Real.log (s - 1) / s := by ring

/-! ## Cells -/

/-- Log data `(A, lA, B, lB)` of a cell. -/
abbrev CertLog := ℚ × ℚ × ℚ × ℚ

def certSmin (c d q0 q1 : ℚ) : ℚ := (c - d * q0 - q1) / (9 / 100)

/-- The cell polynomial `4/α · L(s) τ(s) τ₀(x) τ₁(y)`. -/
def certCellP (c d p0 q0 p1 q1 : ℚ) : Option CertLog → CPoly
  | none => []
  | some (A, lA, B, lB) =>
    let smin := certSmin c d q0 q1
    let smax := certSmin c d p0 p1
    let m := (smin + smax) / 2
    let m0 := (p0 + q0) / 2
    let m1 := (p1 + q1) / 2
    let kap := (lB - lA) / (B - A)
    CPoly.mul (CPoly.mul (CPoly.mul [(4 / (9 / 100), 0, 0)]
        (CPoly.aff (lA - kap * A + kap * (c / (9 / 100))) (-(kap * (d / (9 / 100))))
          (-(kap * (1 / (9 / 100))))))
        (CPoly.aff (2 / m - c / (9 / 100) / m ^ 2) (d / (9 / 100) / m ^ 2) (1 / (9 / 100) / m ^ 2)))
      (CPoly.mul (CPoly.aff (2 / m0) (-1 / m0 ^ 2) 0) (CPoly.aff (2 / m1) 0 (-1 / m1 ^ 2)))

def certPCellOk (c d p0 q0 p1 q1 : ℚ) : Option CertLog → Bool
  | none => decide (0 < p0 ∧ p0 < q0 ∧ 0 < p1 ∧ p1 < q1 ∧ certSmin c d p0 p1 ≤ 2)
  | some (A, lA, B, lB) =>
    decide (0 < p0 ∧ p0 < q0 ∧ 0 < p1 ∧ p1 < q1 ∧ 0 ≤ d ∧ 2 ≤ A ∧ A < B ∧ B ≤ 4 ∧
      0 < certSmin c d q0 q1 ∧ certSmin c d p0 p1 ≤ B ∧ lA ≤ lB ∧
      (A ≤ certSmin c d q0 q1 ∨ lA ≤ 0)) && certLogLowOk (A - 1) lA && certLogLowOk (B - 1) lB

/-- The integrand `k(x,y) = 4 𝒻((c - d x - y)/α) / (α x y)`. -/
noncomputable def certK (c d x y : ℝ) : ℝ :=
  4 * (profileLower ((c - d * x - y) / (9 / 100)) / (9 / 100 * (x * y)))

theorem certK_nonneg {c d x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 ≤ certK c d x y := by
  unfold certK
  have := cert_profileLower_nonneg' ((c - d * x - y) / (9 / 100))
  positivity

theorem cert_tangent_inv {m x : ℝ} (hm : 0 < m) (hx : 0 < x) (hx2 : x ≤ 2 * m) :
    0 ≤ 2 / m + -1 / m ^ 2 * x ∧ 2 / m + -1 / m ^ 2 * x ≤ 1 / x := by
  constructor
  · have : 2 / m + -1 / m ^ 2 * x = (2 * m - x) / m ^ 2 := by field_simp; ring
    rw [this]; apply div_nonneg (by linarith) (by positivity)
  · have : 1 / x - (2 / m + -1 / m ^ 2 * x) = (x - m) ^ 2 / (x * m ^ 2) := by field_simp; ring
    have : 0 ≤ (x - m) ^ 2 / (x * m ^ 2) := by positivity
    linarith

theorem certCell_sound {c d p0 q0 p1 q1 : ℚ} {dat : Option CertLog}
    (h : certPCellOk c d p0 q0 p1 q1 dat = true) {x y : ℝ}
    (hx : x ∈ Icc (p0 : ℝ) q0) (hy : y ∈ Icc (p1 : ℝ) q1) :
    CPoly.eval (certCellP c d p0 q0 p1 q1 dat) x y ≤ certK c d x y := by
  rcases dat with _ | ⟨A, lA, B, lB⟩
  · simp only [certPCellOk, decide_eq_true_eq] at h
    obtain ⟨hp0, -, hp1, -⟩ := h
    have hx0 : (0:ℝ) < x := lt_of_lt_of_le (by exact_mod_cast hp0) hx.1
    have hy0 : (0:ℝ) < y := lt_of_lt_of_le (by exact_mod_cast hp1) hy.1
    simp only [certCellP, CPoly.eval_nil]
    exact certK_nonneg hx0 hy0
  simp only [certPCellOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp0, hpq0, hp1, hpq1, hd, hA, hAB, hB, hsmin, hsmax, hll, hcase⟩, hlA⟩, hlB⟩ := h
  have hlAR := certLogLowOk_sound hlA
  have hlBR := certLogLowOk_sound hlB
  push_cast at hlAR hlBR
  have hp0R : (0:ℝ) < p0 := by exact_mod_cast hp0
  have hp1R : (0:ℝ) < p1 := by exact_mod_cast hp1
  have hdR : (0:ℝ) ≤ d := by exact_mod_cast hd
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le hp0R hx.1
  have hy0 : (0:ℝ) < y := lt_of_lt_of_le hp1R hy.1
  set smin : ℝ := ((c:ℝ) - d * q0 - q1) / (9 / 100) with hsminE
  set smax : ℝ := ((c:ℝ) - d * p0 - p1) / (9 / 100) with hsmaxE
  have csmin : ((certSmin c d q0 q1 : ℚ) : ℝ) = smin := by simp [certSmin, hsminE]
  have csmax : ((certSmin c d p0 p1 : ℚ) : ℝ) = smax := by simp [certSmin, hsmaxE]
  have hsminR : 0 < smin := by rw [← csmin]; exact_mod_cast hsmin
  have hsmaxR : smax ≤ B := by rw [← csmax]; exact_mod_cast hsmax
  have hcaseR : (A:ℝ) ≤ smin ∨ (lA:ℝ) ≤ 0 := by
    rcases hcase with h | h
    · left; rw [← csmin]; exact_mod_cast h
    · right; exact_mod_cast h
  set s : ℝ := ((c:ℝ) - d * x - y) / (9 / 100) with hsE
  have hdx1 : (d:ℝ) * x ≤ d * q0 := mul_le_mul_of_nonneg_left hx.2 hdR
  have hdx2 : (d:ℝ) * p0 ≤ d * x := mul_le_mul_of_nonneg_left hx.1 hdR
  have hs1 : smin ≤ s := by
    rw [hsminE, hsE]; apply div_le_div_of_nonneg_right _ (by norm_num); linarith [hy.2]
  have hs2 : s ≤ smax := by
    rw [hsmaxE, hsE]; apply div_le_div_of_nonneg_right _ (by norm_num); linarith [hy.1]
  have hflow := cert_flow (A := A) (B := B) (lA := lA) (lB := lB)
    (by exact_mod_cast hA) (by exact_mod_cast hAB) (by exact_mod_cast hB)
    (by simpa using hlAR) (by simpa using hlBR) (by exact_mod_cast hll) hsminR hs1 hs2 hsmaxR
    hcaseR
  have ht0 := cert_tangent_inv (m := ((p0:ℝ) + q0) / 2) (by linarith [hx.1, hx.2]) hx0
    (by linarith [hx.2])
  have ht1 := cert_tangent_inv (m := ((p1:ℝ) + q1) / 2) (by linarith [hy.1, hy.2]) hy0
    (by linarith [hy.2])
  set Lt := ((lA:ℝ) + (lB - lA) / (B - A) * (s - A)) *
      (2 / ((smin + smax) / 2) - s / ((smin + smax) / 2) ^ 2) with hLt
  set τ0 := 2 / (((p0:ℝ) + q0) / 2) + -1 / (((p0:ℝ) + q0) / 2) ^ 2 * x with hτ0
  set τ1 := 2 / (((p1:ℝ) + q1) / 2) + -1 / (((p1:ℝ) + q1) / 2) ^ 2 * y with hτ1
  have heval : CPoly.eval (certCellP c d p0 q0 p1 q1 (some (A, lA, B, lB))) x y =
      4 / (9 / 100) * Lt * (τ0 * τ1) := by
    simp only [certCellP, CPoly.eval_mul, CPoly.eval_aff, certSmin]
    simp only [CPoly.eval_cons, CPoly.eval_nil]
    rw [hLt, hτ0, hτ1, hsE, hsminE, hsmaxE]
    push_cast
    ring
  rw [heval]
  unfold certK
  have hk : 4 * (profileLower s / (9 / 100 * (x * y))) =
      4 / (9 / 100) * profileLower s * ((1 / x) * (1 / y)) := by field_simp
  rw [← hsE, hk]
  have hττ : 0 ≤ τ0 * τ1 := mul_nonneg ht0.1 ht1.1
  have h11 : τ0 * τ1 ≤ (1 / x) * (1 / y) := mul_le_mul ht0.2 ht1.2 ht1.1 (by positivity)
  rcases le_or_gt Lt 0 with hL | hL
  · have : 4 / (9 / 100) * Lt * (τ0 * τ1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hττ
    have : 0 ≤ 4 / (9 / 100) * profileLower s * ((1 / x) * (1 / y)) := by
      have := cert_profileLower_nonneg' s; positivity
    linarith
  · have h1 : 4 / (9 / 100) * Lt ≤ 4 / (9 / 100) * profileLower s := by linarith
    exact mul_le_mul h1 h11 hττ (by have := cert_profileLower_nonneg' s; positivity)

theorem certK_continuousOn_y {c d x : ℝ} (hx : 0 < x) :
    ContinuousOn (fun y => certK c d x y) (Ioi 0) := by
  unfold certK
  apply ContinuousOn.mul continuousOn_const
  apply ContinuousOn.div (cert_continuous_profileLower.comp_continuousOn (by fun_prop))
    (by fun_prop)
  intro y hy
  have : (0:ℝ) < y := hy
  positivity

theorem certK_intervalIntegrable_y {c d x p q : ℝ} (hx : 0 < x) (hp : 0 < p) (hq : 0 < q) :
    IntervalIntegrable (fun y => certK c d x y) volume p q := by
  apply ContinuousOn.intervalIntegrable
  apply (certK_continuousOn_y hx).mono
  intro y hy
  rcases le_total p q with h | h
  · rw [uIcc_of_le h] at hy; exact lt_of_lt_of_le hp hy.1
  · rw [uIcc_of_ge h] at hy; exact lt_of_lt_of_le hq hy.1

theorem CPoly.continuous_eval_x (P : CPoly) (y : ℝ) : Continuous fun x => CPoly.eval P x y :=
  (CPoly.continuous_eval P).comp (by fun_prop : Continuous fun x : ℝ => (x, y))

theorem CPoly.continuous_eval_y (P : CPoly) (x : ℝ) : Continuous fun y => CPoly.eval P x y :=
  (CPoly.continuous_eval P).comp (by fun_prop : Continuous fun y : ℝ => (x, y))

/-! ## The `y`-chain of a strip -/

abbrev CertStrip := ℚ × List (ℚ × Option CertLog) × Option CertLog

def certYOk (c d p0 q0 : ℚ) : ℚ → List (ℚ × Option CertLog) → Bool
  | _, [] => true
  | p1, (q1, dat) :: rest => certPCellOk c d p0 q0 p1 q1 dat && certYOk c d p0 q0 q1 rest

def certYPoly (c d p0 q0 : ℚ) : ℚ → List (ℚ × Option CertLog) → CPoly
  | _, [] => []
  | p1, (q1, dat) :: rest =>
    CPoly.intY (certCellP c d p0 q0 p1 q1 dat) p1 q1 ++ certYPoly c d p0 q0 q1 rest

def certYLast : ℚ → List (ℚ × Option CertLog) → ℚ
  | p1, [] => p1
  | _, (q1, _) :: rest => certYLast q1 rest

theorem certPCellOk_pos {c d p0 q0 p1 q1 : ℚ} {dat : Option CertLog}
    (h : certPCellOk c d p0 q0 p1 q1 dat = true) : 0 < p0 ∧ p0 < q0 ∧ 0 < p1 ∧ p1 < q1 := by
  rcases dat with _ | ⟨A, lA, B, lB⟩
  · simp only [certPCellOk, decide_eq_true_eq] at h; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · simp only [certPCellOk, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1⟩

theorem certYOk_sound {c d p0 q0 : ℚ} {x : ℝ} (hx : x ∈ Icc (p0:ℝ) q0) (hx0 : 0 < x) :
    ∀ (L : List (ℚ × Option CertLog)) (p1 : ℚ), certYOk c d p0 q0 p1 L = true → 0 < p1 →
      CPoly.eval (certYPoly c d p0 q0 p1 L) x 1 ≤
        ∫ y in (p1:ℝ)..(certYLast p1 L : ℝ), certK c d x y ∧ p1 ≤ certYLast p1 L
  | [], p1, _, _ => by simp [certYPoly, certYLast, CPoly.eval]
  | (q1, dat) :: rest, p1, h, hp1 => by
    simp only [certYOk, Bool.and_eq_true] at h
    obtain ⟨hcell, hrest⟩ := h
    obtain ⟨-, -, -, hpq1⟩ := certPCellOk_pos hcell
    obtain ⟨ih, hlast⟩ := certYOk_sound hx hx0 rest q1 hrest (hp1.trans hpq1)
    simp only [certYPoly, certYLast, CPoly.eval_append]
    refine ⟨?_, hpq1.le.trans hlast⟩
    have hp1R : (0:ℝ) < p1 := by exact_mod_cast hp1
    have hpq1R : (p1:ℝ) < q1 := by exact_mod_cast hpq1
    have hlastR : (q1:ℝ) ≤ certYLast q1 rest := by exact_mod_cast hlast
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (certK_intervalIntegrable_y hx0 hp1R (hp1R.trans hpq1R))
      (certK_intervalIntegrable_y hx0 (hp1R.trans hpq1R) (by linarith))]
    have hc : CPoly.eval (CPoly.intY (certCellP c d p0 q0 p1 q1 dat) p1 q1) x 1 ≤
        ∫ y in (p1:ℝ)..(q1:ℝ), certK c d x y := by
      rw [← CPoly.integral_intY]
      apply intervalIntegral.integral_mono_on hpq1R.le
        ((CPoly.continuous_eval_y _ x).intervalIntegrable _ _)
        (certK_intervalIntegrable_y hx0 hp1R (hp1R.trans hpq1R))
      intro y hy
      exact certCell_sound hcell hx hy
    linarith

theorem certDiag_sound {c d p0 q0 : ℚ} {dat : Option CertLog}
    (h : certPCellOk c d p0 q0 p0 q0 dat = true) {x : ℝ} (hx : x ∈ Icc (p0:ℝ) q0) :
    CPoly.eval (CPoly.intYDiag (certCellP c d p0 q0 p0 q0 dat) p0) x 1 ≤
      ∫ y in (p0:ℝ)..x, certK c d x y := by
  obtain ⟨hp0, -, -, -⟩ := certPCellOk_pos h
  have hp0R : (0:ℝ) < p0 := by exact_mod_cast hp0
  have hx0 : 0 < x := lt_of_lt_of_le hp0R hx.1
  rw [← CPoly.integral_intYDiag]
  apply intervalIntegral.integral_mono_on hx.1
    ((CPoly.continuous_eval_y _ x).intervalIntegrable _ _)
    (certK_intervalIntegrable_y hx0 hp0R hx0)
  intro y hy
  exact certCell_sound h hx ⟨hy.1, hy.2.trans hx.2⟩

/-! ## Strips and the `x`-chain -/

/-- Inner integral: `∫_{ys}^{x} k(x,·)` (diagonal mode) or `∫_{ys}^{ye} k(x,·)`. -/
noncomputable def certInner (c d : ℝ) (diag : Bool) (ys ye x : ℝ) : ℝ :=
  ∫ y in ys..(if diag then x else ye), certK c d x y

def certStripOk (c d : ℚ) (diag : Bool) (ys ye p0 : ℚ) (S : CertStrip) : Bool :=
  certYOk c d p0 S.1 ys S.2.1 && decide (0 < ys ∧ p0 < S.1) &&
    (if diag then decide (certYLast ys S.2.1 = p0) && certPCellOk c d p0 S.1 p0 S.1 S.2.2
     else decide (certYLast ys S.2.1 = ye))

def certStripPoly (c d : ℚ) (diag : Bool) (ys p0 : ℚ) (S : CertStrip) : CPoly :=
  certYPoly c d p0 S.1 ys S.2.1 ++
    (if diag then CPoly.intYDiag (certCellP c d p0 S.1 p0 S.1 S.2.2) p0 else [])

theorem certStrip_sound {c d : ℚ} {diag : Bool} {ys ye p0 : ℚ} {S : CertStrip}
    (h : certStripOk c d diag ys ye p0 S = true) (hp0 : 0 < p0) {x : ℝ}
    (hx : x ∈ Icc (p0:ℝ) S.1) :
    CPoly.eval (certStripPoly c d diag ys p0 S) x 1 ≤ certInner c d diag ys ye x := by
  simp only [certStripOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hY, hys, -⟩, hmode⟩ := h
  have hx0 : 0 < x := lt_of_lt_of_le (by exact_mod_cast hp0) hx.1
  obtain ⟨hy, -⟩ := certYOk_sound hx hx0 S.2.1 ys hY hys
  unfold certStripPoly certInner
  rw [CPoly.eval_append]
  cases diag
  · simp only [if_false, Bool.false_eq_true, decide_eq_true_eq] at hmode ⊢
    rw [hmode] at hy
    simp [CPoly.eval_nil]
    exact hy
  · simp only [if_true, Bool.and_eq_true, decide_eq_true_eq] at hmode ⊢
    obtain ⟨hl, hdg⟩ := hmode
    rw [hl] at hy
    have hd := certDiag_sound hdg hx
    have hysR : (0:ℝ) < ys := by exact_mod_cast hys
    have hp0R : (0:ℝ) < p0 := by exact_mod_cast hp0
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (certK_intervalIntegrable_y hx0 hysR hp0R) (certK_intervalIntegrable_y hx0 hp0R hx0)]
    linarith

def certXOk (c d : ℚ) (diag : Bool) (ys ye : ℚ) : ℚ → List CertStrip → Bool
  | _, [] => true
  | p0, S :: rest => certStripOk c d diag ys ye p0 S && certXOk c d diag ys ye S.1 rest

def certXSum (c d : ℚ) (diag : Bool) (ys : ℚ) : ℚ → List CertStrip → ℚ
  | _, [] => 0
  | p0, S :: rest => CPoly.intX (certStripPoly c d diag ys p0 S) p0 S.1 +
      certXSum c d diag ys S.1 rest

def certXLast : ℚ → List CertStrip → ℚ
  | p0, [] => p0
  | _, S :: rest => certXLast S.1 rest

theorem certXLast_ge {c d : ℚ} {diag : Bool} {ys ye : ℚ} :
    ∀ (L : List CertStrip) (p0 : ℚ), certXOk c d diag ys ye p0 L = true → p0 ≤ certXLast p0 L
  | [], _, _ => le_rfl
  | S :: rest, p0, h => by
    simp only [certXOk, Bool.and_eq_true] at h
    have : p0 < S.1 := by
      simp only [certStripOk, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.2.2
    exact this.le.trans (certXLast_ge rest S.1 h.2)

theorem certXOk_sound {c d : ℚ} {diag : Bool} {ys ye : ℚ} :
    ∀ (L : List CertStrip) (p0 : ℚ), certXOk c d diag ys ye p0 L = true → 0 < p0 →
      IntervalIntegrable (certInner c d diag ys ye) volume p0 (certXLast p0 L) →
      ((certXSum c d diag ys p0 L : ℚ) : ℝ) ≤
        ∫ x in (p0:ℝ)..(certXLast p0 L : ℝ), certInner c d diag ys ye x ∧ p0 ≤ certXLast p0 L
  | [], p0, _, _, _ => by simp [certXSum, certXLast]
  | S :: rest, p0, h, hp0, hint => by
    simp only [certXOk, Bool.and_eq_true] at h
    obtain ⟨hS, hrest⟩ := h
    have hpq : p0 < S.1 := by
      simp only [certStripOk, Bool.and_eq_true, decide_eq_true_eq] at hS; exact hS.1.2.2
    have hpqR : (p0:ℝ) < S.1 := by exact_mod_cast hpq
    simp only [certXLast] at hint ⊢
    -- monotonicity of the last point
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
    obtain ⟨ih, -⟩ := certXOk_sound rest S.1 hrest (hp0.trans hpq) hint2
    refine ⟨?_, hpq.le.trans hlast⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    simp only [certXSum]
    push_cast
    have hc : (CPoly.intX (certStripPoly c d diag ys p0 S) p0 S.1 : ℝ) ≤
        ∫ x in (p0:ℝ)..(S.1:ℝ), certInner c d diag ys ye x := by
      rw [← CPoly.integral_intX]
      apply intervalIntegral.integral_mono_on hpqR.le
        ((CPoly.continuous_eval_x _ 1).intervalIntegrable _ _) hint1
      intro x hx
      exact certStrip_sound hS hp0 hx
    linarith

/-- Full pair check. -/
def certPairCheck (c d : ℚ) (diag : Bool) (ys ye x0 : ℚ) (L : List CertStrip)
    (x1 target : ℚ) : Bool :=
  certXOk c d diag ys ye x0 L && decide (0 < x0 ∧ certXLast x0 L = x1 ∧
    target ≤ certXSum c d diag ys x0 L)

theorem certPairCheck_sound {c d : ℚ} {diag : Bool} {ys ye x0 x1 target : ℚ}
    {L : List CertStrip} (h : certPairCheck c d diag ys ye x0 L x1 target = true)
    (hint : IntervalIntegrable (certInner c d diag ys ye) volume x0 x1) :
    (target : ℝ) ≤ ∫ x in (x0:ℝ)..(x1:ℝ), certInner c d diag ys ye x := by
  simp only [certPairCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hok, hx0, hlast, ht⟩ := h
  rw [← hlast] at hint ⊢
  obtain ⟨h1, -⟩ := certXOk_sound L x0 hok hx0 hint
  have : (target:ℝ) ≤ certXSum c d diag ys x0 L := by exact_mod_cast ht
  linarith

end Goldbach1745928.V7.Weight
