import Goldbach1745928.V7.Spectral.LargeSieveHoloW3

/-!
# Holomorphic strong large sieve: the geometric weights (owner: yuju)

`S_n = {2j+2 : j < n}`, `w_K(k) = e·r^{k-1}`, `r = e^{-1/K}`.  With `y = z²`, `z = r e^{iv}`:
`(1-y)² ∑_{j<n} (2j+1) y^j = 1 + y - (2n+1) y^n + (2n-1) y^{n+1}` (`odd_weight_closed`), so
`|holoG| ≤ 6e/|1-z²|²` once `n r^{2n} ≤ 1/2`, and `|1-z²|² = (1-r²)² + 4r² sin² v`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

namespace HoloG

lemma odd_weight_closed (y : ℂ) (n : ℕ) :
    (1 - y) ^ 2 * ∑ j ∈ range n, ((2 * j + 1 : ℕ) : ℂ) * y ^ j =
      1 + y - (2 * n + 1) * y ^ n + (2 * n - 1) * y ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma geom_closed (y : ℂ) (n : ℕ) :
    (1 - y) * ∑ j ∈ range n, y ^ j = 1 - y ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring

/-- `|1 - z²|² = (1-r²)² + 4 r² sin² v` for `z = r e^{iv}`. -/
lemma normSq_one_sub (r v : ℝ) :
    ‖1 - ((r : ℂ) * Complex.exp (I * (v : ℂ))) ^ 2‖ ^ 2 =
      (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin v ^ 2 := by
  have e : ((r : ℂ) * Complex.exp (I * (v : ℂ))) ^ 2 =
      ((r ^ 2 * Real.cos (2 * v) : ℝ) : ℂ) + ((r ^ 2 * Real.sin (2 * v) : ℝ) : ℂ) * I := by
    rw [mul_pow, ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (I * v) = ((2 * v : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  rw [e, ← Complex.normSq_eq_norm_sq]
  rw [show (1 : ℂ) - (((r ^ 2 * Real.cos (2 * v) : ℝ) : ℂ) + ((r ^ 2 * Real.sin (2 * v) : ℝ) : ℂ) * I)
      = ((1 - r ^ 2 * Real.cos (2 * v) : ℝ) : ℂ) + ((-(r ^ 2 * Real.sin (2 * v)) : ℝ) : ℂ) * I by
    push_cast; ring, Complex.normSq_add_mul_I]
  rw [Real.cos_two_mul, Real.sin_two_mul]
  have hc : Real.cos v ^ 2 = 1 - Real.sin v ^ 2 := by linarith [Real.sin_sq_add_cos_sq v]
  linear_combination (4 * r ^ 4 * (Real.cos v ^ 2 + (1 - Real.sin v ^ 2)) - 4 * r ^ 2 * (1 + r ^ 2)
    + 4 * r ^ 4 * Real.sin v ^ 2) * hc

/-- `|∑_{j<n} (2j+1) y^j| ≤ 8/|1-y|²` when `|y| ≤ 1`, `n|y|^n ≤ 1`, `y ≠ 1`. -/
lemma odd_weight_bound (y : ℂ) (n : ℕ) (hy : ‖y‖ ≤ 1) (hn : (n : ℝ) * ‖y‖ ^ n ≤ 1) (h1 : y ≠ 1) :
    ‖∑ j ∈ range n, ((2 * j + 1 : ℕ) : ℂ) * y ^ j‖ ≤ 8 / ‖1 - y‖ ^ 2 := by
  have hp : 0 < ‖1 - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm h1))
  rw [le_div_iff₀ (by positivity), mul_comm, ← norm_pow, ← norm_mul, odd_weight_closed]
  have h0 : ‖y‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hy
  have h2 : ‖y‖ ^ (n + 1) ≤ ‖y‖ ^ n := pow_le_pow_of_le_one (norm_nonneg _) hy (by omega)
  calc ‖1 + y - (2 * n + 1) * y ^ n + (2 * n - 1) * y ^ (n + 1)‖
      ≤ ‖(1 : ℂ)‖ + ‖y‖ + ‖(2 * (n : ℂ) + 1)‖ * ‖y‖ ^ n + ‖(2 * (n : ℂ) - 1)‖ * ‖y‖ ^ (n + 1) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_pow]
        refine add_le_add ?_ le_rfl
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, norm_pow]
        exact add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 1 + 1 + (2 * n + 1) * ‖y‖ ^ n + (2 * n + 1) * ‖y‖ ^ n := by
        have e1 : ‖(2 * (n : ℂ) + 1)‖ = 2 * n + 1 := by
          rw [show (2 * (n : ℂ) + 1) = ((2 * n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
        have e2 : ‖(2 * (n : ℂ) - 1)‖ ≤ 2 * n + 1 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, Complex.norm_natCast, Complex.norm_ofNat, norm_one]
        rw [e1, norm_one]
        have : 0 ≤ ‖y‖ ^ (n + 1) := by positivity
        nlinarith
    _ ≤ 8 := by nlinarith

end HoloG

open HoloG

/-- The weight set `{2, 4, …, 2n}`. -/
def holoS (n : ℕ) : Finset ℕ := (range n).image (fun j => 2 * j + 2)

/-- The geometric weights `e · r^{k-1}`, `r = e^{-1/K}`. -/
def holoWt (K : ℝ) (k : ℕ) : ℝ := Real.exp 1 * Real.exp (-1 / K) ^ (k - 1)

lemma holoS_spec (n : ℕ) : ∀ k ∈ holoS n, Even k ∧ 2 ≤ k := by
  intro k hk
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
  exact ⟨⟨j + 1, by ring⟩, by omega⟩

lemma holoWt_nonneg (K : ℝ) (k : ℕ) : 0 ≤ holoWt K k := by unfold holoWt; positivity

lemma holoG_holoS (n : ℕ) (K v : ℝ) : holoG (holoS n) (holoWt K) v =
    ∑ j ∈ range n, Real.exp 1 * ((2 * j + 1 : ℕ) : ℝ) * (Real.exp (-1 / K) ^ (2 * j + 1) *
      Real.cos (((2 * j + 1 : ℕ) : ℝ) * v)) := by
  unfold holoG holoS
  rw [Finset.sum_image fun a _ b _ h => by omega]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold holoWt
  simp only [show 2 * j + 2 - 1 = 2 * j + 1 by omega]
  ring


namespace HoloG

lemma re_pow (r v : ℝ) (ℓ : ℕ) :
    (((r : ℂ) * Complex.exp (I * (v : ℂ))) ^ ℓ).re = r ^ ℓ * Real.cos (ℓ * v) := by
  rw [mul_pow, ← Complex.exp_nat_mul, show (ℓ : ℂ) * (I * v) = ((ℓ * v : ℝ) : ℂ) * I by
    push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  congr 1
  rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

end HoloG

/-- **Pointwise bound for the cosine polynomial.** -/
theorem holoG_bound (K : ℝ) (hK : 0 < K) (n : ℕ)
    (hn : (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1) (v : ℝ) :
    |holoG (holoS n) (holoWt K) v| ≤ 8 * Real.exp 1 /
      ((1 - Real.exp (-1 / K) ^ 2) ^ 2 + 4 * Real.exp (-1 / K) ^ 2 * Real.sin v ^ 2) := by
  set r := Real.exp (-1 / K) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_neg_of_pos (by positivity))
  set z : ℂ := (r : ℂ) * Complex.exp (I * (v : ℂ)) with hz
  have hnz : ‖z‖ = r := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_comm I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hD : 0 < (1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin v ^ 2 := by
    have : 0 < 1 - r ^ 2 := by nlinarith
    positivity
  have hE : holoG (holoS n) (holoWt K) v = Real.exp 1 *
      (z * ∑ j ∈ range n, ((2 * j + 1 : ℕ) : ℂ) * (z ^ 2) ^ j).re := by
    rw [holoG_holoS, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show z * (((2 * j + 1 : ℕ) : ℂ) * (z ^ 2) ^ j) = (((2 * j + 1 : ℕ) : ℝ) : ℂ) *
      z ^ (2 * j + 1) by push_cast; ring, Complex.re_ofReal_mul, hz, HoloG.re_pow]
    ring
  have hy : ‖z ^ 2‖ = r ^ 2 := by rw [norm_pow, hnz]
  have hy1 : z ^ 2 ≠ 1 := by
    intro h; have := congrArg norm h; rw [hy, norm_one] at this; nlinarith
  have hb := HoloG.odd_weight_bound (z ^ 2) n (by rw [hy]; nlinarith) (by rw [hy]; exact hn) hy1
  have hN := HoloG.normSq_one_sub r v
  rw [← hz] at hN
  rw [hE, abs_mul, abs_of_pos (Real.exp_pos 1), show 8 * Real.exp 1 / ((1 - r ^ 2) ^ 2 +
    4 * r ^ 2 * Real.sin v ^ 2) = Real.exp 1 * (8 / ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin v ^ 2))
    by ring]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
  calc |(z * ∑ j ∈ range n, ((2 * j + 1 : ℕ) : ℂ) * (z ^ 2) ^ j).re|
      ≤ ‖z * ∑ j ∈ range n, ((2 * j + 1 : ℕ) : ℂ) * (z ^ 2) ^ j‖ := Complex.abs_re_le_norm _
    _ ≤ 1 * (8 / ‖1 - z ^ 2‖ ^ 2) := by
        rw [norm_mul, hnz]; exact mul_le_mul hr1.le hb (norm_nonneg _) zero_le_one
    _ = _ := by rw [one_mul, hN]


lemma integral_holoG (S : Finset ℕ) (w : ℕ → ℝ) (b : ℝ) :
    ∫ v in (0 : ℝ)..b, holoG S w v =
      ∑ k ∈ S, w k * Real.sin (((k - 1 : ℕ) : ℝ) * b) := by
  have hd : ∀ v ∈ Set.uIcc (0 : ℝ) b, HasDerivAt
      (fun v => ∑ k ∈ S, w k * Real.sin (((k - 1 : ℕ) : ℝ) * v)) (holoG S w v) v := by
    intro v _
    unfold holoG
    refine HasDerivAt.fun_sum fun k _ => ?_
    have := ((hasDerivAt_id v).const_mul (((k - 1 : ℕ) : ℝ))).sin.const_mul (w k)
    simp only [id, mul_one] at this
    exact this.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((holoG_cont S w).intervalIntegrable _ _)]
  simp

/-- `|∫_0^b holoG| ≤ 2e / √D(b)`. -/
theorem integral_holoG_bound (K : ℝ) (hK : 0 < K) (n : ℕ) (b : ℝ) :
    |∫ v in (0 : ℝ)..b, holoG (holoS n) (holoWt K) v| ≤ 2 * Real.exp 1 /
      Real.sqrt ((1 - Real.exp (-1 / K) ^ 2) ^ 2 + 4 * Real.exp (-1 / K) ^ 2 * Real.sin b ^ 2) := by
  set r := Real.exp (-1 / K) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_neg_of_pos (by positivity))
  set z : ℂ := (r : ℂ) * Complex.exp (I * (b : ℂ)) with hz
  have hnz : ‖z‖ = r := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_comm I,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have him : ∀ ℓ : ℕ, (z ^ ℓ).im = r ^ ℓ * Real.sin (ℓ * b) := by
    intro ℓ
    rw [hz, mul_pow, ← Complex.exp_nat_mul, show (ℓ : ℂ) * (I * b) = ((ℓ * b : ℝ) : ℂ) * I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_pow, Complex.im_ofReal_mul]
    congr 1
    rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hE : ∫ v in (0 : ℝ)..b, holoG (holoS n) (holoWt K) v =
      Real.exp 1 * (z * ∑ j ∈ range n, (z ^ 2) ^ j).im := by
    rw [integral_holoG, holoS, Finset.sum_image fun a _ b _ h => by omega, Finset.mul_sum,
      Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show z * (z ^ 2) ^ j = z ^ (2 * j + 1) by ring, him]
    unfold holoWt
    simp only [show 2 * j + 2 - 1 = 2 * j + 1 by omega]
    push_cast; ring
  have hy : ‖z ^ 2‖ = r ^ 2 := by rw [norm_pow, hnz]
  have hy1 : z ^ 2 ≠ 1 := by
    intro h; have := congrArg norm h; rw [hy, norm_one] at this; nlinarith
  have hp : 0 < ‖1 - z ^ 2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hy1))
  have hN := HoloG.normSq_one_sub r b
  rw [← hz] at hN
  have hsq : Real.sqrt ((1 - r ^ 2) ^ 2 + 4 * r ^ 2 * Real.sin b ^ 2) = ‖1 - z ^ 2‖ := by
    rw [← hN, Real.sqrt_sq (norm_nonneg _)]
  rw [hsq, hE, abs_mul, abs_of_pos (Real.exp_pos 1),
    show 2 * Real.exp 1 / ‖1 - z ^ 2‖ = Real.exp 1 * (2 / ‖1 - z ^ 2‖) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
  have hg := HoloG.geom_closed (z ^ 2) n
  have hS : ‖∑ j ∈ range n, (z ^ 2) ^ j‖ ≤ 2 / ‖1 - z ^ 2‖ := by
    rw [le_div_iff₀ hp, mul_comm, ← norm_mul, hg]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow, hy]
    have : (r ^ 2) ^ n ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
    linarith
  calc |(z * ∑ j ∈ range n, (z ^ 2) ^ j).im| ≤ ‖z * ∑ j ∈ range n, (z ^ 2) ^ j‖ :=
        Complex.abs_im_le_norm _
    _ ≤ 1 * (2 / ‖1 - z ^ 2‖) := by
        rw [norm_mul, hnz]; exact mul_le_mul hr1.le hS (norm_nonneg _) zero_le_one
    _ = 2 / ‖1 - z ^ 2‖ := one_mul _


lemma holoWt_ge_one (K : ℝ) (hK : 0 < K) (k : ℕ) (hk : ((k - 1 : ℕ) : ℝ) ≤ K) :
    1 ≤ holoWt K k := by
  unfold holoWt
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  apply Real.one_le_exp
  have : ((k - 1 : ℕ) : ℝ) * (-1 / K) ≥ -1 := by
    rw [mul_div_assoc', ge_iff_le, le_div_iff₀ hK]; linarith
  linarith

lemma holoWt_sum (K : ℝ) (hK : 0 < K) (n : ℕ)
    (hn : (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1) :
    ∑ k ∈ holoS n, holoWt K k * ((k - 1 : ℕ) : ℝ) ≤
      8 * Real.exp 1 / (1 - Real.exp (-1 / K) ^ 2) ^ 2 := by
  have h := holoG_bound K hK n hn 0
  have e : holoG (holoS n) (holoWt K) 0 = ∑ k ∈ holoS n, holoWt K k * ((k - 1 : ℕ) : ℝ) := by
    unfold holoG; simp
  rw [e, Real.sin_zero] at h
  have h0 : 0 ≤ ∑ k ∈ holoS n, holoWt K k * ((k - 1 : ℕ) : ℝ) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (holoWt_nonneg K k) (Nat.cast_nonneg _)
  rw [abs_of_nonneg h0] at h
  simpa using h

lemma one_sub_r_sq (K : ℝ) (hK : 1 ≤ K) : 2 / (3 * K) ≤ 1 - Real.exp (-1 / K) ^ 2 := by
  have hK0 : 0 < K := by linarith
  rw [← Real.exp_nat_mul]
  set t := 2 / K with ht
  have e : ((2 : ℕ) : ℝ) * (-1 / K) = -t := by rw [ht]; push_cast; ring
  rw [e]
  have ht0 : 0 < t := by positivity
  have ht2 : t ≤ 2 := by rw [ht, div_le_iff₀ hK0]; linarith
  have h1 : Real.exp (-t) ≤ 1 / (1 + t) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp t])
  have h2 : t / 3 ≤ 1 - 1 / (1 + t) := by
    rw [show 1 - 1 / (1 + t) = t / (1 + t) by field_simp; ring]
    exact div_le_div_of_nonneg_left ht0.le (by positivity) (by linarith)
  have h3 : 2 / (3 * K) = t / 3 := by rw [ht]; field_simp
  linarith

lemma exists_holoN (K : ℝ) (hK : 0 < K) (M : ℕ) :
    ∃ n : ℕ, M ≤ n ∧ (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1 := by
  have hr1 : Real.exp (-1 / K) ^ 2 < 1 := by
    have : Real.exp (-1 / K) < 1 :=
      Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_neg_of_pos (by positivity))
    nlinarith [Real.exp_pos (-1 / K)]
  have ht := tendsto_self_mul_const_pow_of_lt_one (by positivity) hr1
  have hev := (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and
    (Filter.eventually_ge_atTop M)
  obtain ⟨n, hn1, hn2⟩ := hev.exists
  exact ⟨n, hn2, hn1.le⟩

end Goldbach1745928.V7.Spectral
