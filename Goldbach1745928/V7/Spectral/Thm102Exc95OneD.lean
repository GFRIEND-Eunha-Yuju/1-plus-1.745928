import Goldbach1745928.V7.Spectral.Thm102Exc95OneC

/-!
# Lichtman Lemma 9.2 for `N ≥ 1/2`: abstract assembly (adapted from spec2)

spec2's switched-level set `exc92S` has the lower cutoff `2πY⌊N⌋/(e⁴Q)`, which is `0` when
`N < 1`.  Here `e1S` uses `2πYN/(e⁴Q)` instead (valid since `√(mn) ≥ ⌊N⌋ + 1 > N` for
`m, n > ⌊N⌋`), and spec2's `excS_92_abs`, `S_sum_le` are restated for it with `1/2 ≤ N`.
-/

noncomputable section

open Complex Finset MeasureTheory ComplexConjugate

namespace Goldbach1745928.V7.Spectral

/-- The switched levels `c ∈ (2πYN/(e⁴Q), eK₀/Q]`. -/
def e1S (Q Y N : ℝ) (N1 : ℕ) : Finset ℕ :=
  (Icc 1 (exc92K Y N1)).filter (fun c => 2 * Real.pi * Y * N / (Real.exp 4 * Q) < c ∧
    (c : ℝ) ≤ Real.exp 1 * exc92K Y N1 / Q)

lemma e1_sqrt_mn_gt {N : ℝ} {N1 m n : ℕ} (hm : m ∈ Ioc ⌊N⌋₊ N1) (hn : n ∈ Ioc ⌊N⌋₊ N1) :
    N < Real.sqrt ((m : ℝ) * n) := by
  have hm' := Finset.mem_Ioc.mp hm
  have hn' := Finset.mem_Ioc.mp hn
  have h1 : (⌊N⌋₊ : ℝ) + 1 ≤ m := by exact_mod_cast hm'.1
  have h2 : (⌊N⌋₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn'.1
  have hN : N < ⌊N⌋₊ + 1 := Nat.lt_floor_add_one N
  have ha : (0 : ℝ) ≤ ⌊N⌋₊ := by positivity
  refine lt_of_lt_of_le hN ?_
  rw [Real.le_sqrt (by positivity) (by positivity)]
  nlinarith

lemma e1_Ak_eq_zero {w : ℝ → ℂ} (hsupp : Function.support w ⊆ Set.Icc 1 2) {Y : ℝ} (hY : 0 < Y)
    {N : ℝ} {N1 k : ℕ} (hk : 1 ≤ k) (hka : (k : ℝ) ≤ 2 * Real.pi * Y * N) :
    Ak w Y ⌊N⌋₊ N1 k = 0 := by
  unfold Ak
  refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
  have hz : w (4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n)) = 0 := by
    apply Function.notMem_support.mp
    intro hmem
    have h2 := (hsupp hmem).2
    have hs := e1_sqrt_mn_gt hm hn
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have : 2 < 4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hkpos]
      have := mul_lt_mul_of_pos_left hs (by positivity : 0 < 4 * Real.pi * Y)
      nlinarith
    linarith
  rw [hz, mul_zero]

lemma e1_weight_zero {g : ℝ → ℝ} (hg0 : ∀ u, g u ≠ 0 → -1 < u ∧ u < 4) {w : ℝ → ℂ}
    (hsupp : Function.support w ⊆ Set.Icc 1 2) {Y Q N : ℝ} (hY : 0 < Y) (hQ : 0 < Q)
    (N1 : ℕ) :
    ∀ c ∈ Icc 1 (exc92K Y N1), c ∉ e1S Q Y N N1 → ∀ k ∈ Icc 1 (exc92K Y N1), c ∣ k →
      ((g (Real.log ((k : ℝ) / c / Q)) : ℝ) : ℂ) *
        ((((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Ak w Y ⌊N⌋₊ N1 k) = 0 := by
  intro c hc hcS k hk _
  have hk1 := (Finset.mem_Icc.mp hk).1
  have hkK := (Finset.mem_Icc.mp hk).2
  have hc1 := (Finset.mem_Icc.mp hc).1
  by_cases hka : (k : ℝ) ≤ 2 * Real.pi * Y * N
  · rw [e1_Ak_eq_zero hsupp hY hk1 hka]; simp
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
/-- **spec2's `excS_92_abs` (Lemma 9.2, abstract form) for `1/2 ≤ N` and `e1S`.** -/
theorem e1_excS_92_abs {D : SpectralFamily} {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) {Cw : ℝ}
    (hC : ∀ j : ℕ, j ≤ 2 → ∀ y, ‖iteratedDeriv j w y‖ ≤ Cw) {g : ℝ → ℝ}
    (hg01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1) (hg1 : ∀ u, 0 ≤ u → u ≤ 3 → g u = 1)
    (hg0 : ∀ u, g u ≠ 0 → -1 < u ∧ u < 4) {V : ℝ → ℂ} (hVc : Continuous V)
    (hVi : ∀ k : ℕ, Integrable (fun ξ => |ξ| ^ k * ‖V ξ‖))
    (hv : ∀ u : ℝ, ((g u : ℝ) : ℂ) =
      ∫ ξ, V ξ * Complex.exp (((2 * Real.pi * ξ * u : ℝ) : ℂ) * I))
    {Y Q N : ℝ} (hY : 0 < Y) (hQ : 1 ≤ Q) (hN : 1 / 2 ≤ N) {N1 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊)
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
    (hB : ∀ τ : ℝ, ∑ c ∈ e1S Q Y N N1, ∑' j, excTerm (D c) Y N (twc N N1 τ) j ≤
      (1 + τ ^ 2) * Bnd) :
    excS D Q Y N (indC ⌊N⌋₊ N1) ≤
      (sepConst2 V * (4 * A * Bnd + 8 * N * ∑ c ∈ e1S Q Y N N1, R' c) +
        ∑ q ∈ Icc 1 (exc92L Q Y N1), g (Real.log ((q : ℝ) / Q)) * R q) / c' := by
  have hQ0 : 0 < Q := by linarith
  set b := indC ⌊N⌋₊ N1
  set K0 := exc92K Y N1
  set L0 := exc92L Q Y N1
  set S := e1S Q Y N N1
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
      ⌊N⌋₊ N1 K0 L0 (le_max_left _ _) S hSs (e1_weight_zero hg0 hsupp hY hQ0 N1)
  have hS1 : ∀ c ∈ S, 1 ≤ c := fun c hc => (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
  have hbd := e1_sigma_bound hw hsupp hC hVc hVi hY hQ0 hN h2 hK0 S hS1 hA R'
    (fun c hc => hR' c (hS1 c hc)) (fun c hc => hLU c (hS1 c hc))
    (fun c hc => hsum c (hS1 c hc)) hB
  rw [← hSig] at hbd
  refine s1.trans (s2.trans (div_le_div_of_nonneg_right ?_ hc'.le))
  have := (le_abs_self _).trans (abs_sgn_re_le hsgn (∑ q ∈ Icc 1 L0, ((gq q : ℝ) : ℂ) * G q))
  linarith

lemma e1_S_sum_le {Q Y N : ℝ} (hQ : 0 < Q) (hY : 0 < Y) (hN : 1 / 2 ≤ N) {N1 : ℕ}
    (h2 : N1 ≤ ⌊2 * N⌋₊) {K X : ℝ} (hK : 0 ≤ K) (hX : 0 ≤ X) :
    ∑ c ∈ e1S Q Y N N1, K * (1 + 1 / (c : ℝ) * X) ≤
      K * (8 * Real.pi * Real.exp 1 * Y * N / Q + 8 * Real.exp 5 * X) := by
  have hN0 : 0 < N := by linarith
  have hN1 : (N1 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))
  have hK0 : (exc92K Y N1 : ℝ) ≤ 4 * Real.pi * Y * N1 := Nat.floor_le (by positivity)
  set T := K * (1 + Real.exp 4 * Q * X / (Real.pi * Y * N))
  have hT : 0 ≤ T := by positivity
  set B := 8 * Real.pi * Real.exp 1 * Y * N / Q
  have hterm : ∀ c ∈ e1S Q Y N N1, K * (1 + 1 / (c : ℝ) * X) ≤ T := by
    intro c hc
    obtain ⟨hc0, hlo, -⟩ := Finset.mem_filter.mp hc
    have hc1 := (Finset.mem_Icc.mp hc0).1
    have hcpos : (0 : ℝ) < c := by exact_mod_cast hc1
    simp only [T]
    gcongr
    rw [one_div_mul_eq_div, div_le_div_iff₀ hcpos (by positivity)]
    rw [div_lt_iff₀ (by positivity)] at hlo
    have : 0 ≤ Real.pi * Y * N := by positivity
    have h3 : Real.pi * Y * N ≤ c * (Real.exp 4 * Q) := by linarith
    linarith [mul_le_mul_of_nonneg_left h3 hX]
  have hcard : ((e1S Q Y N N1).card : ℝ) ≤ B := by
    refine card_le_of_lt (by positivity) fun c hc => ?_
    obtain ⟨hc0, -, hhi⟩ := Finset.mem_filter.mp hc
    refine ⟨(Finset.mem_Icc.mp hc0).1, hhi.trans ?_⟩
    simp only [B]
    rw [div_le_div_iff_of_pos_right hQ]
    have := mul_le_mul_of_nonneg_left hK0 (Real.exp_pos 1).le
    have h4 := mul_le_mul_of_nonneg_left hN1
      (by positivity : 0 ≤ Real.exp 1 * (4 * Real.pi * Y))
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hcard hT).trans (le_of_eq ?_)
  have he : Real.exp 5 = Real.exp 1 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
  simp only [B, T, he]
  field_simp

end Goldbach1745928.V7.Spectral
