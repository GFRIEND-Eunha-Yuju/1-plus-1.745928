import Mathlib

/-!
# Deterministic core of the Möbius bootstrap

For coefficients `f, g` with `‖f‖ ≤ 1`, `‖g k‖ ≤ log k` and the convolution identity
`∑ f(n) log n = -∑ f(d) G(x/d)` (`G` the prefix sums of `g`), small prefix sums of `g`
above `V` and of `f` above `U = x / V` give a bound on `F(x) log x`
(Dirichlet hyperbola + discrete Abel summation).
-/

open Finset

namespace Goldbach1745928.V7.Transfer.MobSW

/-- Prefix sum `∑_{0 < n ≤ t} f n`. -/
noncomputable def Mf (f : ℕ → ℂ) (t : ℕ) : ℂ := ∑ n ∈ Ioc 0 t, f n

@[simp] theorem Mf_zero (f : ℕ → ℂ) : Mf f 0 = 0 := by simp [Mf]

theorem Mf_succ (f : ℕ → ℂ) (t : ℕ) : Mf f (t + 1) = Mf f t + f (t + 1) := by
  unfold Mf; rw [Finset.sum_Ioc_succ_top (Nat.zero_le _)]

/-- Discrete Abel summation for the weight `log x - log n`. -/
theorem abel_log (f : ℕ → ℂ) (x : ℕ) :
    ∑ n ∈ Ioc 0 x, f n * ((Real.log x - Real.log n : ℝ) : ℂ) =
      ∑ j ∈ range x, Mf f j * ((Real.log (j + 1) - Real.log j : ℝ) : ℂ) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_Ioc_succ_top (Nat.zero_le _), Finset.sum_range_succ, ← ih]
    have h : ∀ n ∈ Ioc 0 x, f n * ((Real.log ((x + 1 : ℕ) : ℝ) - Real.log n : ℝ) : ℂ) =
        f n * ((Real.log (x + 1) - Real.log x : ℝ) : ℂ) +
          f n * ((Real.log x - Real.log n : ℝ) : ℂ) := by
      intro n _; push_cast; ring
    rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [Mf, sub_self, Complex.ofReal_zero, mul_zero, add_zero]
    ring

theorem log_succ_sub_le (j : ℕ) (hj : 1 ≤ j) :
    0 ≤ Real.log (j + 1) - Real.log j ∧ Real.log (j + 1) - Real.log j ≤ 1 / j := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  constructor
  · have := Real.log_le_log hj' (by linarith : (j : ℝ) ≤ j + 1); linarith
  · rw [← Real.log_div (by linarith) hj'.ne']
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (j + 1) / j)
    have e : ((j : ℝ) + 1) / j - 1 = 1 / j := by field_simp; ring
    linarith

/-- Bound for the Abel remainder: trivial below `U`, `εM` above. -/
theorem abel_bound (f : ℕ → ℂ) (x U : ℕ) (hf : ∀ n, ‖f n‖ ≤ 1) (εM : ℝ) (hεM : 0 ≤ εM)
    (hM : ∀ t, U ≤ t → t ≤ x → ‖Mf f t‖ ≤ εM * t) :
    ‖∑ j ∈ range x, Mf f j * ((Real.log (j + 1) - Real.log j : ℝ) : ℂ)‖ ≤ U + εM * x := by
  have htriv : ∀ t, ‖Mf f t‖ ≤ t := by
    intro t; unfold Mf
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun n _ => hf n).trans ?_
    simp
  have hterm : ∀ j ∈ range x, ‖Mf f j * ((Real.log (j + 1) - Real.log j : ℝ) : ℂ)‖ ≤
      (if j < U then 1 else 0) + εM := by
    intro j hj
    rw [mem_range] at hj
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp; split_ifs <;> linarith
    obtain ⟨h0, h1⟩ := log_succ_sub_le j hj1
    rw [abs_of_nonneg h0]
    have hjpos : (0 : ℝ) < j := by exact_mod_cast hj1
    split_ifs with hjU
    · have := mul_le_mul (htriv j) h1 h0 hjpos.le
      rw [show (j : ℝ) * (1 / j) = 1 by field_simp] at this
      linarith
    · have := mul_le_mul (hM j (by omega) hj.le) h1 h0 (by positivity)
      rw [show εM * (j : ℝ) * (1 / j) = εM by field_simp] at this
      linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, card_range, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((range x).filter (· < U)).card ≤ U := by
    refine (Finset.card_le_card ?_).trans (card_range U).le
    intro j; simp
  have : (((range x).filter (· < U)).card : ℝ) ≤ U := by exact_mod_cast this
  linarith

theorem sum_inv_le (n : ℕ) : ∑ d ∈ Ioc 0 n, (1 / (d : ℝ)) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  have e : Icc 1 n = Ioc 0 n := by ext; simp; omega
  simpa [e, one_div] using h

/-- Hyperbola splitting at `U`. -/
theorem hyperbola_split (f g : ℕ → ℂ) (x U : ℕ) (hU : U ≤ x) :
    ∑ d ∈ Ioc 0 x, f d * Mf g (x / d) =
      ∑ d ∈ Ioc 0 U, f d * Mf g (x / d) +
        ∑ e ∈ Ioc 0 (x / (U + 1)), g e * (Mf f (x / e) - Mf f U) := by
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le U) hU]
  congr 1
  simp only [Mf, Finset.mul_sum]
  rw [Finset.sum_comm' (t' := Ioc 0 (x / (U + 1))) (s' := fun e => Ioc U (x / e))]
  · refine Finset.sum_congr rfl fun e he => ?_
    have he1 : 0 < e := (mem_Ioc.mp he).1
    have hUe : U ≤ x / e := by
      have h2 := (mem_Ioc.mp he).2
      rw [Nat.le_div_iff_mul_le (by omega)] at h2 ⊢
      nlinarith
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le U) hUe, add_sub_cancel_left, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  · intro d e
    simp only [mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      rw [Nat.le_div_iff_mul_le (by omega)] at h4
      refine ⟨⟨h1, ?_⟩, h3, ?_⟩
      · rw [Nat.le_div_iff_mul_le h3]; nlinarith
      · rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      rw [Nat.le_div_iff_mul_le h3] at h2
      refine ⟨⟨h1, ?_⟩, h3, ?_⟩
      · nlinarith
      · rw [Nat.le_div_iff_mul_le (by omega)]; nlinarith

theorem part1_bound (f g : ℕ → ℂ) (x U V : ℕ) (hUV : U * V ≤ x) (hUx : U ≤ x) (hf : ∀ n, ‖f n‖ ≤ 1)
    (εP : ℝ) (hεP : 0 ≤ εP) (hP : ∀ t, V ≤ t → t ≤ x → ‖Mf g t‖ ≤ εP * t) :
    ‖∑ d ∈ Ioc 0 U, f d * Mf g (x / d)‖ ≤ εP * x * (1 + Real.log x) := by
  have hterm : ∀ d ∈ Ioc 0 U, ‖f d * Mf g (x / d)‖ ≤ εP * x * (1 / (d : ℝ)) := by
    intro d hd
    obtain ⟨hd0, hdU⟩ := mem_Ioc.mp hd
    have hV : V ≤ x / d := by
      rw [Nat.le_div_iff_mul_le hd0]; nlinarith
    rw [norm_mul]
    have h1 := hP (x / d) hV (Nat.div_le_self _ _)
    have h2 : ((x / d : ℕ) : ℝ) ≤ x / d := Nat.cast_div_le
    have h3 : εP * ((x / d : ℕ) : ℝ) ≤ εP * x * (1 / (d : ℝ)) := by
      rw [mul_one_div, mul_div_assoc]; exact mul_le_mul_of_nonneg_left h2 hεP
    have := mul_le_mul (hf d) (h1.trans h3) (norm_nonneg _) zero_le_one
    linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  have hx : 0 ≤ εP * x := by positivity
  refine mul_le_mul_of_nonneg_left ((sum_inv_le U).trans ?_) hx
  rcases Nat.eq_zero_or_pos U with rfl | hU
  · simp [Real.log_natCast_nonneg]
  · have := Real.log_le_log (by exact_mod_cast hU) (by exact_mod_cast hUx : (U : ℝ) ≤ x)
    linarith

theorem part2_bound (f g : ℕ → ℂ) (x U V : ℕ) (hV : x < (U + 1) * V)
    (hg : ∀ k, ‖g k‖ ≤ Real.log k) (εM : ℝ) (hεM : 0 ≤ εM)
    (hM : ∀ t, U ≤ t → t ≤ x → ‖Mf f t‖ ≤ εM * t) :
    ‖∑ e ∈ Ioc 0 (x / (U + 1)), g e * (Mf f (x / e) - Mf f U)‖ ≤
      2 * εM * x * Real.log V * (1 + Real.log V) := by
  have hlV : 0 ≤ Real.log V := Real.log_natCast_nonneg V
  have hterm : ∀ e ∈ Ioc 0 V, ‖(if e ≤ x / (U + 1) then g e * (Mf f (x / e) - Mf f U)
      else 0)‖ ≤ 2 * εM * x * Real.log V * (1 / (e : ℝ)) := by
    intro e he
    obtain ⟨he0, -⟩ := mem_Ioc.mp he
    have hepos : (0 : ℝ) < e := by exact_mod_cast he0
    split_ifs with hex
    · have hex' := hex
      rw [Nat.le_div_iff_mul_le (by omega)] at hex'
      have heV : e < V := by
        by_contra h; push Not at h; nlinarith
      have hUe : U + 1 ≤ x / e := by rw [Nat.le_div_iff_mul_le he0]; nlinarith
      have hxe : ((x / e : ℕ) : ℝ) ≤ x / e := Nat.cast_div_le
      have hUe' : (U : ℝ) ≤ x / e := by
        have : ((U + 1 : ℕ) : ℝ) ≤ ((x / e : ℕ) : ℝ) := by exact_mod_cast hUe
        push_cast at this; linarith
      have hA := hM (x / e) (by omega) (Nat.div_le_self _ _)
      have hB := hM U le_rfl (by
        have := Nat.div_le_self x e; omega)
      have hD : ‖Mf f (x / e) - Mf f U‖ ≤ 2 * εM * (x / e) := by
        refine (norm_sub_le _ _).trans ?_
        have := mul_le_mul_of_nonneg_left hxe hεM
        have := mul_le_mul_of_nonneg_left hUe' hεM
        linarith
      have hge : ‖g e‖ ≤ Real.log V :=
        (hg e).trans (Real.log_le_log hepos (by exact_mod_cast heV.le))
      rw [norm_mul]
      calc ‖g e‖ * ‖Mf f (x / e) - Mf f U‖ ≤ Real.log V * (2 * εM * (x / e)) :=
            mul_le_mul hge hD (norm_nonneg _) hlV
        _ = _ := by ring
    · simp; positivity
  have hsub : Ioc 0 (x / (U + 1)) ⊆ Ioc 0 V := by
    intro e he
    obtain ⟨h0, h1⟩ := mem_Ioc.mp he
    rw [Nat.le_div_iff_mul_le (by omega)] at h1
    refine mem_Ioc.mpr ⟨h0, ?_⟩
    by_contra h; push Not at h; nlinarith
  have hS : Ioc 0 (x / (U + 1)) = (Ioc 0 V).filter (fun e => e ≤ x / (U + 1)) := by
    ext e; constructor
    · intro h; exact mem_filter.mpr ⟨hsub h, (mem_Ioc.mp h).2⟩
    · intro h; obtain ⟨h1, h2⟩ := mem_filter.mp h; exact mem_Ioc.mpr ⟨(mem_Ioc.mp h1).1, h2⟩
  rw [hS, Finset.sum_filter]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  have : 0 ≤ 2 * εM * x * Real.log V := by positivity
  exact mul_le_mul_of_nonneg_left (sum_inv_le V) this

/-- **Core bound** of one bootstrap step. -/
theorem core_bound (f g : ℕ → ℂ) (x U V : ℕ) (hUV : U * V ≤ x) (hUx : U ≤ x)
    (hV : x < (U + 1) * V) (hf : ∀ n, ‖f n‖ ≤ 1) (hg : ∀ k, ‖g k‖ ≤ Real.log k)
    (hid : ∑ n ∈ Ioc 0 x, f n * (Real.log n : ℂ) = -∑ d ∈ Ioc 0 x, f d * Mf g (x / d))
    (εM εP : ℝ) (hεM : 0 ≤ εM) (hεP : 0 ≤ εP)
    (hM : ∀ t, U ≤ t → t ≤ x → ‖Mf f t‖ ≤ εM * t)
    (hP : ∀ t, V ≤ t → t ≤ x → ‖Mf g t‖ ≤ εP * t) :
    ‖Mf f x‖ * Real.log x ≤ εP * x * (1 + Real.log x) +
      2 * εM * x * Real.log V * (1 + Real.log V) + U + εM * x := by
  have key : Mf f x * (Real.log x : ℂ) = ∑ n ∈ Ioc 0 x, f n * (Real.log n : ℂ) +
      ∑ n ∈ Ioc 0 x, f n * ((Real.log x - Real.log n : ℝ) : ℂ) := by
    unfold Mf; rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    push_cast; ring
  rw [hid, abel_log, hyperbola_split f g x U hUx] at key
  have hl : 0 ≤ Real.log x := Real.log_natCast_nonneg x
  have h1 := part1_bound f g x U V hUV hUx hf εP hεP hP
  have h2 := part2_bound f g x U V hV hg εM hεM hM
  have h3 := abel_bound f x U hf εM hεM hM
  have : ‖Mf f x‖ * Real.log x = ‖Mf f x * (Real.log x : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl]
  rw [this, key]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  have := norm_add_le (∑ d ∈ Ioc 0 U, f d * Mf g (x / d))
    (∑ e ∈ Ioc 0 (x / (U + 1)), g e * (Mf f (x / e) - Mf f U))
  linarith

end Goldbach1745928.V7.Transfer.MobSW
