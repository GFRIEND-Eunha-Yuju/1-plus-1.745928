import Goldbach1745928.V7.Spectral.ExceptionalKl94
import Goldbach1745928.V7.Spectral.ExceptionalSep

/-!
# Lichtman's bound for `T` in the proof of (9.19) (owner: spec2)

For a smooth `w` supported in `[1,2]`, `1 ≤ a < N₁`:
`∑_{k≤K} ‖∑_{a<m,n≤N₁} S(m,n;k) w(4π√(mn) Y/k)‖ ≪_ε (K N₁²)^ε (K² + K N₁²)`
(Fourier separation of `√(mn)` and `k`, Abel summation in `m`, `n`, Theorem 9.4).
-/

noncomputable section

open Complex Finset MeasureTheory

namespace Goldbach1745928.V7.Spectral

/-- `g = w ∘ exp` is smooth with compact support. -/
lemma wexp_facts {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) :
    HasCompactSupport (fun u => w (Real.exp u)) ∧
      ContDiff ℝ (⊤ : ℕ∞) (fun u => w (Real.exp u)) := by
  refine ⟨HasCompactSupport.intro (isCompact_Icc (a := 0) (b := Real.log 2)) fun u hu => ?_,
    hw.comp Real.contDiff_exp⟩
  by_contra h
  have hm := hsupp (Function.mem_support.mpr h)
  apply hu
  constructor
  · by_contra hneg; push Not at hneg
    have : Real.exp u < 1 := Real.exp_lt_one_iff.mpr hneg
    linarith [hm.1]
  · rw [Real.le_log_iff_exp_le (by norm_num)]; exact hm.2

/-- The twist `n^{iτ}` (as in `abel2_family`). -/
abbrev tw (τ : ℝ) (n : ℕ) : ℂ := ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I)

lemma norm_tw (τ : ℝ) {n : ℕ} (hn : 0 < n) : ‖tw τ n‖ = 1 := by
  unfold tw; rw [Complex.norm_natCast_cpow_of_pos hn]; simp

lemma continuous_tw {n : ℕ} (hn : 0 < n) : Continuous fun ξ : ℝ => tw (Real.pi * ξ) n := by
  unfold tw
  refine Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hn.ne'))

lemma exp_split (ξ A : ℝ) (hA : 0 < A) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Complex.exp (((2 * Real.pi * ξ * Real.log (A * Real.sqrt ((m : ℝ) * n)) : ℝ) : ℂ) * I) =
      Complex.exp (((2 * Real.pi * ξ * Real.log A : ℝ) : ℂ) * I) *
        tw (Real.pi * ξ) m * tw (Real.pi * ξ) n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hl : Real.log (A * Real.sqrt ((m : ℝ) * n)) =
      Real.log A + Real.log m / 2 + Real.log n / 2 := by
    rw [Real.log_mul hA.ne' (by positivity), Real.log_sqrt (by positivity),
      Real.log_mul hm'.ne' hn'.ne']
    ring
  unfold tw
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hm.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast hn.ne'), ← Complex.exp_add,
    ← Complex.exp_add, hl]
  have e1 : Complex.log (m : ℂ) = ((Real.log m : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hm'.le]
  have e2 : Complex.log (n : ℂ) = ((Real.log n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hn'.le]
  rw [e1, e2]
  congr 1
  push_cast
  ring

/-- Separation: `w(A√(mn)) = ∫ G(ξ) e(ξ log A) m^{iπξ} n^{iπξ} dξ`. -/
lemma w_sep {w : ℝ → ℂ} {G : ℝ → ℂ}
    (hG : ∀ u : ℝ, w (Real.exp u) = ∫ ξ, G ξ * Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * I))
    (A : ℝ) (hA : 0 < A) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    w (A * Real.sqrt ((m : ℝ) * n)) = ∫ ξ, G ξ *
      (Complex.exp (((2 * Real.pi * ξ * Real.log A : ℝ) : ℂ) * I) *
        tw (Real.pi * ξ) m * tw (Real.pi * ξ) n) := by
  have hx : 0 < A * Real.sqrt ((m : ℝ) * n) := by
    have : (0 : ℝ) < m * n := by positivity
    positivity
  rw [← Real.exp_log hx, hG]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  rw [exp_split ξ A hA hm hn]

lemma integrable_of_pow0 {G : ℝ → ℂ} (hGc : Continuous G)
    (hGi : Integrable (fun ξ => |ξ| ^ (0 : ℕ) * ‖G ξ‖)) : Integrable G := by
  simp only [pow_zero, one_mul] at hGi
  exact (integrable_norm_iff hGc.aestronglyMeasurable).mp hGi

/-- Per-`k` bound after separation. -/
lemma sep_norm_le {w G : ℝ → ℂ}
    (hG : ∀ u : ℝ, w (Real.exp u) = ∫ ξ, G ξ * Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * I))
    (hGI : Integrable G) (A : ℝ) (hA : 0 < A) (s : Finset ℕ)
    (hs : ∀ m ∈ s, 0 < m) (S : ℕ → ℕ → ℂ) :
    ‖∑ m ∈ s, ∑ n ∈ s, S m n * w (A * Real.sqrt ((m : ℝ) * n))‖ ≤
      ∫ ξ, ‖G ξ‖ * ‖∑ m ∈ s, ∑ n ∈ s, tw (Real.pi * ξ) m * tw (Real.pi * ξ) n * S m n‖ := by
  set E : ℝ → ℂ := fun ξ => Complex.exp (((2 * Real.pi * ξ * Real.log A : ℝ) : ℂ) * I)
  have hEc : Continuous E := by fun_prop
  have hE1 : ∀ ξ, ‖E ξ‖ = 1 := fun ξ => Complex.norm_exp_ofReal_mul_I _
  set f : ℕ → ℕ → ℝ → ℂ := fun m n ξ => G ξ * (E ξ * tw (Real.pi * ξ) m * tw (Real.pi * ξ) n) * S m n
  have hfi : ∀ m ∈ s, ∀ n ∈ s, Integrable (f m n) := by
    intro m hm n hn
    have hc : Continuous fun ξ => E ξ * tw (Real.pi * ξ) m * tw (Real.pi * ξ) n :=
      (hEc.mul (continuous_tw (hs m hm))).mul (continuous_tw (hs n hn))
    have hb : ∀ ξ, ‖E ξ * tw (Real.pi * ξ) m * tw (Real.pi * ξ) n‖ ≤ 1 := fun ξ => by
      rw [norm_mul, norm_mul, hE1, norm_tw _ (hs m hm), norm_tw _ (hs n hn)]; norm_num
    exact (hGI.mul_bdd hc.aestronglyMeasurable (Filter.Eventually.of_forall hb)).mul_const _
  have e : ∑ m ∈ s, ∑ n ∈ s, S m n * w (A * Real.sqrt ((m : ℝ) * n)) =
      ∫ ξ, ∑ m ∈ s, ∑ n ∈ s, f m n ξ := by
    rw [integral_finsetSum _ fun m hm => integrable_finsetSum _ fun n hn => hfi m hm n hn]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finsetSum _ fun n hn => hfi m hm n hn]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [w_sep hG A hA (hs m hm) (hs n hn), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [f, E]; ring
  rw [e]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have : ∑ m ∈ s, ∑ n ∈ s, f m n ξ =
      (G ξ * E ξ) * ∑ m ∈ s, ∑ n ∈ s, tw (Real.pi * ξ) m * tw (Real.pi * ξ) n * S m n := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [f]; ring
  simp only
  rw [this, norm_mul, norm_mul, hE1, mul_one]

/-- The constant `∫ |G(ξ)| (1 + 2π|ξ|)² dξ`. -/
def sepConst (G : ℝ → ℂ) : ℝ := ∫ ξ, ‖G ξ‖ * (1 + 2 * Real.pi * |ξ|) ^ 2

lemma integrable_sepWeight {G : ℝ → ℂ} (hGi : ∀ k : ℕ, Integrable (fun ξ => |ξ| ^ k * ‖G ξ‖)) :
    Integrable (fun ξ => ‖G ξ‖ * (1 + 2 * Real.pi * |ξ|) ^ 2) := by
  have h := ((hGi 0).add ((hGi 1).const_mul (4 * Real.pi))).add
    ((hGi 2).const_mul (4 * Real.pi ^ 2))
  refine h.congr (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [Pi.add_apply]; ring

/-- Lichtman's `T` bound in abstract form: separation + two-variable Abel summation. -/
theorem T_sum {w G : ℝ → ℂ}
    (hG : ∀ u : ℝ, w (Real.exp u) = ∫ ξ, G ξ * Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * I))
    (hGc : Continuous G) (hGi : ∀ k : ℕ, Integrable (fun ξ => |ξ| ^ k * ‖G ξ‖))
    {ι : Type*} (K : Finset ι) (A : ι → ℝ) (hA : ∀ k ∈ K, 0 < A k) (S : ι → ℕ → ℕ → ℂ)
    {a N1 : ℕ} (ha : 1 ≤ a) (h : a < N1) (hS1 : ∑ i ∈ Ioc a (N1 - 1), (1 / (i : ℝ)) ≤ 2)
    {B : ℝ} (hB : ∀ M', a < M' → M' ≤ N1 → ∀ N', a < N' → N' ≤ N1 →
      ∑ k ∈ K, ‖∑ m ∈ Ioc a M', ∑ n ∈ Ioc a N', S k m n‖ ≤ B) :
    ∑ k ∈ K, ‖∑ m ∈ Ioc a N1, ∑ n ∈ Ioc a N1, S k m n * w (A k * Real.sqrt ((m : ℝ) * n))‖ ≤
      sepConst G * B := by
  have hGI := integrable_of_pow0 hGc (hGi 0)
  have hpos : ∀ m ∈ Ioc a N1, 0 < m := fun m hm => by
    have := (Finset.mem_Ioc.mp hm).1; omega
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hB N1 h le_rfl N1 h le_rfl)
  set H : ι → ℝ → ℝ := fun k ξ =>
    ‖∑ m ∈ Ioc a N1, ∑ n ∈ Ioc a N1, tw (Real.pi * ξ) m * tw (Real.pi * ξ) n * S k m n‖
  have hHc : ∀ k, Continuous (H k) := fun k => by
    refine continuous_norm.comp (continuous_finsetSum _ fun m hm =>
      continuous_finsetSum _ fun n hn => ?_)
    exact ((continuous_tw (hpos m hm)).mul (continuous_tw (hpos n hn))).mul continuous_const
  have hHb : ∀ k ξ, ‖H k ξ‖ ≤ ∑ m ∈ Ioc a N1, ∑ n ∈ Ioc a N1, ‖S k m n‖ := fun k ξ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [norm_mul, norm_mul, norm_tw _ (hpos m hm), norm_tw _ (hpos n hn)]; simp
  have hint : ∀ k ∈ K, Integrable (fun ξ => ‖G ξ‖ * H k ξ) := fun k _ =>
    hGI.norm.mul_bdd (hHc k).aestronglyMeasurable (Filter.Eventually.of_forall (hHb k))
  calc ∑ k ∈ K, ‖∑ m ∈ Ioc a N1, ∑ n ∈ Ioc a N1, S k m n * w (A k * Real.sqrt ((m : ℝ) * n))‖
      ≤ ∑ k ∈ K, ∫ ξ, ‖G ξ‖ * H k ξ :=
        Finset.sum_le_sum fun k hk => sep_norm_le hG hGI (A k) (hA k hk) _ hpos (S k)
    _ = ∫ ξ, ∑ k ∈ K, ‖G ξ‖ * H k ξ := (integral_finsetSum _ hint).symm
    _ ≤ ∫ ξ, ‖G ξ‖ * (1 + 2 * Real.pi * |ξ|) ^ 2 * B := by
        refine integral_mono (integrable_finsetSum _ hint)
          ((integrable_sepWeight hGi).mul_const B) fun ξ => ?_
        simp only
        rw [← Finset.mul_sum, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hab := abel2_family K S ha h (Real.pi * ξ) hB
        refine hab.trans (mul_le_mul_of_nonneg_right ?_ hB0)
        have h1 : |Real.pi * ξ| * ∑ i ∈ Ioc a (N1 - 1), (1 / (i : ℝ)) ≤ 2 * Real.pi * |ξ| := by
          rw [abs_mul, abs_of_pos Real.pi_pos]
          have := mul_le_mul_of_nonneg_left hS1 (by positivity : 0 ≤ Real.pi * |ξ|)
          linarith
        have h0 : 0 ≤ |Real.pi * ξ| * ∑ i ∈ Ioc a (N1 - 1), (1 / (i : ℝ)) :=
          mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ => by positivity)
        gcongr
    _ = sepConst G * B := by rw [integral_mul_const]; rfl

end Goldbach1745928.V7.Spectral
