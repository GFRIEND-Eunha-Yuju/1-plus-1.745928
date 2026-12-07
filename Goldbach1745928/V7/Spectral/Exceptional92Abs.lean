import Goldbach1745928.V7.Spectral.ExceptionalSigma
import Goldbach1745928.V7.Spectral.ExceptionalWeight
import Goldbach1745928.V7.Spectral.ExceptionalAbs

/-!
# Lemma 9.2, abstract assembly (owner: spec2)

From per-level lower bounds (`level_919`) at the levels `q`, per-level upper bounds
(`level_upper`) at the switched levels `c`, a smooth level weight `g` with Fourier
representation `V`:
`S(Q,Y,N) ≤ (K₂(4A·Bnd + 8N∑_{c∈S}R'_c) + ∑_q g(log(q/Q)) R_q)/c'`, where `Bnd` bounds the
twisted exceptional sums over the switched levels `c ∈ S` (`c ≍ YN/Q`).
-/

noncomputable section

open Complex Finset MeasureTheory ComplexConjugate

namespace Goldbach1745928.V7.Spectral

/-- Moduli bound `K₀ = ⌊4πYN₁⌋`. -/
def exc92K (Y : ℝ) (N1 : ℕ) : ℕ := ⌊4 * Real.pi * Y * N1⌋₊

/-- Level bound `L₀`. -/
def exc92L (Q Y : ℝ) (N1 : ℕ) : ℕ := max (exc92K Y N1) ⌊16 * Q⌋₊

/-- The switched levels `c ∈ (2πY⌊N⌋/(e⁴Q), eK₀/Q]`. -/
def exc92S (Q Y N : ℝ) (N1 : ℕ) : Finset ℕ :=
  (Icc 1 (exc92K Y N1)).filter (fun c => 2 * Real.pi * Y * ⌊N⌋₊ / (Real.exp 4 * Q) < c ∧
    (c : ℝ) ≤ Real.exp 1 * exc92K Y N1 / Q)

lemma exp3_ge_16 : (16 : ℝ) ≤ Real.exp 3 := by
  have h := Real.exp_one_gt_d9
  have : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  rw [this]; norm_num at h3; linarith

lemma weight_one {g : ℝ → ℝ} (hg1 : ∀ u, 0 ≤ u → u ≤ 3 → g u = 1) {Q : ℝ} (hQ : 0 < Q)
    {q : ℕ} (hq : q ∈ Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊) : g (Real.log ((q : ℝ) / Q)) = 1 := by
  obtain ⟨-, hqQ⟩ := mem_levels hQ.le hq
  have hq16 : (q : ℝ) ≤ 16 * Q :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hq).2).trans (Nat.floor_le (by positivity))
  have hq0 : (0 : ℝ) < q := hQ.trans hqQ
  apply hg1
  · exact Real.log_nonneg (by rw [le_div_iff₀ hQ]; linarith)
  · rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ hQ]
    nlinarith [exp3_ge_16]

lemma weight_zero {g : ℝ → ℝ} (hg0 : ∀ u, g u ≠ 0 → -1 < u ∧ u < 4) {w : ℝ → ℂ}
    (hsupp : Function.support w ⊆ Set.Icc 1 2) {Y Q N : ℝ} (hY : 0 < Y) (hQ : 0 < Q)
    (N1 : ℕ) :
    ∀ c ∈ Icc 1 (exc92K Y N1), c ∉ exc92S Q Y N N1 → ∀ k ∈ Icc 1 (exc92K Y N1), c ∣ k →
      ((g (Real.log ((k : ℝ) / c / Q)) : ℝ) : ℂ) *
        ((((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Ak w Y ⌊N⌋₊ N1 k) = 0 := by
  intro c hc hcS k hk _
  have hk1 := (Finset.mem_Icc.mp hk).1
  have hkK := (Finset.mem_Icc.mp hk).2
  have hc1 := (Finset.mem_Icc.mp hc).1
  by_cases hka : (k : ℝ) ≤ 2 * Real.pi * Y * ⌊N⌋₊
  · rw [Ak_eq_zero hsupp hY hk1 hka]; simp
  by_cases hg : g (Real.log ((k : ℝ) / c / Q)) = 0
  · rw [hg]; simp
  exfalso
  push Not at hka
  obtain ⟨l1, l2⟩ := hg0 _ hg
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
  have hr : (0 : ℝ) < (k : ℝ) / c / Q := by positivity
  rw [Real.log_lt_iff_lt_exp hr, div_div, div_lt_iff₀ (by positivity)] at l2
  rw [Real.lt_log_iff_exp_lt hr, div_div, lt_div_iff₀ (by positivity)] at l1
  apply hcS
  refine Finset.mem_filter.mpr ⟨hc, ?_, ?_⟩
  · rw [div_lt_iff₀ (by positivity)]; nlinarith
  · rw [le_div_iff₀ hQ]
    have hK : (k : ℝ) ≤ exc92K Y N1 := by exact_mod_cast hkK
    have he : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; norm_num
    have := mul_lt_mul_of_pos_left l1 (Real.exp_pos 1)
    have e2 : Real.exp 1 * (Real.exp (-1) * (c * Q)) = c * Q := by rw [← mul_assoc, he, one_mul]
    rw [e2] at this
    linarith [mul_le_mul_of_nonneg_left hK (Real.exp_pos 1).le]

set_option maxHeartbeats 1000000 in
/-- **Lemma 9.2, abstract form.** -/
theorem excS_92_abs {D : SpectralFamily} {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) {Cw : ℝ}
    (hC : ∀ j : ℕ, j ≤ 2 → ∀ y, ‖iteratedDeriv j w y‖ ≤ Cw) {g : ℝ → ℝ}
    (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1) (hg1 : ∀ u, 0 ≤ u → u ≤ 3 → g u = 1)
    (hg0 : ∀ u, g u ≠ 0 → -1 < u ∧ u < 4) {V : ℝ → ℂ} (hVc : Continuous V)
    (hVi : ∀ k : ℕ, Integrable (fun ξ => |ξ| ^ k * ‖V ξ‖))
    (hv : ∀ u : ℝ, ((g u : ℝ) : ℂ) =
      ∫ ξ, V ξ * Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * I))
    {Y Q N : ℝ} (hY : 0 < Y) (hQ : 1 ≤ Q) (hN : 1 ≤ N) {N1 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊)
    {c' sgn : ℝ} (hc' : 0 < c') (hsgn : sgn = 1 ∨ sgn = -1) {A : ℝ} (hA : 0 ≤ A)
    (R R' : ℕ → ℝ) (hR' : ∀ c, 1 ≤ c → 0 ≤ R' c)
    (hlow : ∀ q, 1 ≤ q → ∑' j, excTerm (D q) Y N (indC ⌊N⌋₊ N1) j ≤
      (sgn * (∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (indC ⌊N⌋₊ N1 m) * indC ⌊N⌋₊ N1 n *
          kloostermanSide q 1 1 m n (fun x => w (x * Y))).re + R q) / c')
    (hLU : ∀ c, 1 ≤ c → ∀ φ, KuzTest φ → BesselBumpClass (2 * Cw) (1 / Y) φ →
      ∀ x : ℕ → ℂ,
      ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (x m) * x n * kloostermanSide c 1 1 m n φ‖ ≤
        A * ∑' j, excTerm (D c) Y N x j + R' c * ∑ n ∈ dyadic N, ‖x n‖ ^ 2)
    (hsum : ∀ c, 1 ≤ c → ∀ x : ℕ → ℂ, Summable (excTerm (D c) Y N x)) {Bnd : ℝ}
    (hB : ∀ τ : ℝ, ∑ c ∈ exc92S Q Y N N1, ∑' j, excTerm (D c) Y N (twc N N1 τ) j ≤
      (1 + τ ^ 2) * Bnd) :
    excS D Q Y N (indC ⌊N⌋₊ N1) ≤
      (sepConst2 V * (4 * A * Bnd + 8 * N * ∑ c ∈ exc92S Q Y N N1, R' c) +
        ∑ q ∈ Icc 1 (exc92L Q Y N1), g (Real.log ((q : ℝ) / Q)) * R q) / c' := by
  have hQ0 : 0 < Q := by linarith
  set b := indC ⌊N⌋₊ N1
  set K0 := exc92K Y N1
  set L0 := exc92L Q Y N1
  set S := exc92S Q Y N N1
  have hK0 : 4 * Real.pi * Y * N1 < K0 + 1 := Nat.lt_floor_add_one _
  set E : ℕ → ℝ := fun q => ∑' j, excTerm (D q) Y N b j
  set G : ℕ → ℂ := fun q => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (b m) * b n *
    kloostermanSide q 1 1 m n (fun x => w (x * Y))
  set gq : ℕ → ℝ := fun q => g (Real.log ((q : ℝ) / Q))
  have hE0 : ∀ q, 0 ≤ E q := fun q => tsum_nonneg fun j => excTerm_nonneg _ hY.le N b j
  -- step 1: insert the weight
  have hsub : Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊ ⊆ Icc 1 L0 := fun q hq => by
    obtain ⟨hq1, -⟩ := mem_levels hQ0.le hq
    exact Finset.mem_Icc.mpr ⟨hq1, (Finset.mem_Ioc.mp hq).2.trans (le_max_right _ _)⟩
  have s1 : excS D Q Y N b ≤ ∑ q ∈ Icc 1 L0, gq q * E q := by
    unfold excS
    rw [Finset.sum_congr rfl fun q hq => by
      rw [← one_mul (∑' j, excTerm (D q) Y N b j), ← weight_one hg1 hQ0 hq]]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
      mul_nonneg (hg01 _).1 (hE0 q)
  -- step 2: per-level lower bound
  have s2 : ∑ q ∈ Icc 1 L0, gq q * E q ≤
      (sgn * (∑ q ∈ Icc 1 L0, ((gq q : ℝ) : ℂ) * G q).re +
        ∑ q ∈ Icc 1 L0, gq q * R q) / c' := by
    rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq1 := (Finset.mem_Icc.mp hq).1
    rw [Complex.re_ofReal_mul]
    have := mul_le_mul_of_nonneg_left (hlow q hq1) (hg01 (Real.log ((q : ℝ) / Q))).1
    calc gq q * E q ≤ gq q * ((sgn * (G q).re + R q) / c') := this
      _ = _ := by ring
  -- step 3: the weighted Kloosterman sum
  have hGq : ∀ q, G q = ∑ k ∈ Icc 1 K0,
      (if q ∣ k then (((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Ak w Y ⌊N⌋₊ N1 k else 0) := fun q => by
    simp only [G, b]
    rw [bilin_indC h2, inner_eq hsupp hY q ⌊N⌋₊ N1 K0 hK0]
  have hSig : ∑ q ∈ Icc 1 L0, ((gq q : ℝ) : ℂ) * G q =
      ∑ c ∈ S, ∫ ξ, V ξ * Fc w Y Q ⌊N⌋₊ N1 K0 c ξ := by
    simp_rw [hGq]
    have hSs : S ⊆ Icc 1 K0 := Finset.filter_subset _ _
    exact sigma_eq (v := fun u => ((g u : ℝ) : ℂ)) (integrable_of_pow0 hVc (hVi 0)) hv w Y Q
      ⌊N⌋₊ N1 K0 L0 (le_max_left _ _) S hSs (weight_zero hg0 hsupp hY hQ0 N1)
  have hS1 : ∀ c ∈ S, 1 ≤ c := fun c hc => (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
  have hbd := sigma_bound hw hsupp hC hVc hVi hY hQ0 hN h2 hK0 S hS1 hA R'
    (fun c hc => hR' c (hS1 c hc)) (fun c hc => hLU c (hS1 c hc))
    (fun c hc => hsum c (hS1 c hc)) hB
  rw [← hSig] at hbd
  refine s1.trans (s2.trans (div_le_div_of_nonneg_right ?_ hc'.le))
  have := (le_abs_self _).trans (abs_sgn_re_le hsgn (∑ q ∈ Icc 1 L0, ((gq q : ℝ) : ℂ) * G q))
  linarith

end Goldbach1745928.V7.Spectral
