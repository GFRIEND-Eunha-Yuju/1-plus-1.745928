import Goldbach1745928.V7.Transfer.UpperFinB

/-!
# Upper certificate (A): the density bound at one `N`

`good_Phi_bounds`: the good-box value `goodPhi` is nonnegative, bounded by `Φmax`, and close to
the integrand on the box.  `upper_dens_fixedN`: from per-box bounds at one `N` (good boxes:
`X·A·goodPhi`, bad boxes: `X·A·5q`) and `X ≤ Xlim + κ`, the total density bound of
`UpperSieveData`.
-/

open MeasureTheory Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem good_Phi_bounds {r q m₀ n M : ℕ} {m : MarkedTerm r} {h c μ ρ θ β δ₁ η₁ Φmax : ℝ}
    (hreg : m.Regular h) (hc : 0 < c) (hparam : ∀ t ∈ m.D, (1 + c) * m.z t ≤ m.T t - ∑ i, t i)
    {K : Set (Fin r → ℝ)} (hKD : K ⊆ m.D) (hM : 0 < M) {b : Fin r → ℕ} (hb : b ∈ gridSel M K)
    (hq : 1 ≤ q) (hm₀ : 1 ≤ m₀) (hn : n = q * m₀) (hμ : 0 < μ) (hμh : μ ≤ h / 40)
    (hqμ : 1 / (q : ℝ) ≤ μ / 16) (hm₀μ : 2 / (m₀ : ℝ) ≤ μ / 6)
    (hMμ : 2 * (r + 1) / (M : ℝ) ≤ μ) (hδ₁ : 5 * μ ≤ δ₁) (hρ : 0 < ρ) (hθ : 0 < θ)
    (hθ2 : θ ≤ 1 / 2) (hβ : 0 ≤ β) (hη₁ : 0 < η₁)
    (hBV : ∀ x y x' y' : ℝ, h ≤ y' → y' ≤ 1 → (1 + c) * y' ≤ x' → x' ≤ 1 → |x - x'| ≤ δ₁ →
      |y - y'| ≤ δ₁ →
        Sieve.normConst * Sieve.vF (x / y) / y ≤ Sieve.normConst * Sieve.vF (x' / y') / y' + η₁)
    (hunif : ∀ t ∈ (gridBox M b).set,
      |m.z t - m.z (tbase M b)| ≤ μ ∧ |m.T t - m.T (tbase M b)| ≤ μ)
    (hΦmax : 3 * (Sieve.normConst + 1) / h * 2 + 2 * η₁ + θ * Sieve.normConst / h * 2 +
        4 * ρ / h + 4 * q * β + 5 * θ * q ^ 2 ≤ Φmax) :
    let Φ := goodPhi (m.T (tbase M b) - ∑ i, (gridBox M b).b i - 3 * μ)
      (m.z (tbase M b) - 3 * μ) ρ θ β (1 / q)
    0 ≤ Φ ∧ Φ ≤ Φmax ∧ ∀ t ∈ (gridBox M b).set,
      Φ ≤ Sieve.normConst * Sieve.vF ((m.T t - ∑ i, t i) / m.z t) / m.z t +
        (η₁ + (θ * Sieve.normConst / h * 2 + 4 * ρ / h + 4 * q * β + 5 * θ * q ^ 2)) := by
  intro Φ
  obtain ⟨hy, hy1, -, hxy, hx0, hx35, -, -, hz0, -⟩ :=
    good_vals hreg hc hparam hKD hM hb hq hm₀ hn hμ hμh hqμ hm₀μ hMμ
  have hh := hreg.h_pos
  have hnc := Sieve.normConst_pos
  obtain ⟨h0, h1⟩ := good_phi_le hq hh hy hy1 hxy.le hρ hθ hθ2 hβ
  set x := m.T (tbase M b) - ∑ i, (gridBox M b).b i - 3 * μ
  set y := m.z (tbase M b) - 3 * μ
  have hy0 : 0 < y := by linarith
  have hV1 := vF_le_one hxy.le
  have hV0 : 0 ≤ Sieve.vF (x / y) := le_trans (by positivity) (Sieve.limit_le_vF hxy.le)
  refine ⟨h0, ?_, fun t ht => ?_⟩
  · have : Sieve.normConst * Sieve.vF (x / y) / y ≤ Sieve.normConst * 2 / h := by
      rw [div_le_div_iff₀ hy0 hh]
      have := mul_le_mul_of_nonneg_left hV1 hnc.le
      nlinarith
    have : Sieve.normConst * 2 / h ≤ 3 * (Sieve.normConst + 1) / h * 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hh]; linarith
    linarith
  · obtain ⟨-, htK, hab⟩ := good_geom hM hb
    have htD := hKD (htK ht)
    obtain ⟨hzt, hzti⟩ := hreg.cutoff _ htD
    have hmem := (hreg.mem _ htD).2
    have hpt := hparam _ htD
    have hct := hreg.cap_lt _ htD
    have hs0 : 0 ≤ ∑ i, t i := Finset.sum_nonneg fun i _ => by linarith [(hmem i).1]
    have hczt : 0 ≤ c * m.z t := mul_nonneg hc.le (by linarith)
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    have hsb := sum_b_bad hM ht
    have hst : ∑ i, t i ≤ ∑ i, (gridBox M b).b i := Finset.sum_le_sum fun i _ => (ht i).2
    have hrM : (r : ℝ) / M ≤ μ / 2 := by
      have : (r : ℝ) / M ≤ 2 * (r + 1) / M / 2 := by
        rw [div_div, div_le_div_iff₀ hM' (by positivity)]; nlinarith
      linarith
    obtain ⟨hu1, hu2⟩ := hunif t ht
    rw [abs_le] at hu1 hu2
    have := hBV x y (m.T t - ∑ i, t i) (m.z t) hzt (by nlinarith) hpt (by linarith)
      (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
    linarith

theorem upper_dens_fixedN {F f : ℝ → ℝ} (hFf : SieveProfiles F f) {h : ℝ} {r : ℕ}
    {m : MarkedTerm r} (hreg : m.Regular h) {η : ℝ}
    {c : ℝ} (hc : 0 < c) (hparam : ∀ t ∈ m.D, (1 + c) * m.z t ≤ m.T t - ∑ i, t i)
    {K : Set (Fin r → ℝ)} (hKD : K ⊆ m.D) (hKc : IsCompact K)
    {q m₀ n M : ℕ} (hq : 1 ≤ q) (hm₀ : 1 ≤ m₀) (hn : n = q * m₀) (hM : 0 < M)
    {μ θ ρ η₂ δ₁ η₁ Φmax S₂ κ : ℝ} (hμ : 0 < μ) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hρ : 0 < ρ) (hη₂ : 0 < η₂) (hη₁ : 0 < η₁) (hκ : 0 < κ)
    (hμh : μ ≤ h / 40) (hqμ : 1 / (q : ℝ) ≤ μ / 16) (hm₀μ : 2 / (m₀ : ℝ) ≤ μ / 6)
    (hMμ : 2 * (r + 1) / (M : ℝ) ≤ μ) (hδ₁ : 5 * μ ≤ δ₁)
    (hBV : ∀ x y x' y' : ℝ, h ≤ y' → y' ≤ 1 → (1 + c) * y' ≤ x' → x' ≤ 1 → |x - x'| ≤ δ₁ →
      |y - y'| ≤ δ₁ →
        Sieve.normConst * Sieve.vF (x / y) / y ≤ Sieve.normConst * Sieve.vF (x' / y') / y' + η₁)
    (hunif : ∀ b ∈ gridSel M K, ∀ t ∈ (gridBox M b).set,
      |m.z t - m.z (tbase M b)| ≤ μ ∧ |m.T t - m.T (tbase M b)| ≤ μ)
    (hE : (2 * η₁ + θ * Sieve.normConst / h * 2 + 4 * ρ / h +
        4 * q * bdBudget n m₀ η₂ + 5 * θ * q ^ 2) * (∫ t in m.D, (1 / ∏ i, t i)) ≤
          η * Sieve.normConst / 8)
    (_hβ : bdBudget n m₀ η₂ ≤ 1)
    (hΦmax : 3 * (Sieve.normConst + 1) / h * 2 + 2 * η₁ + θ * Sieve.normConst / h * 2 +
        4 * ρ / h + 4 * q * bdBudget n m₀ η₂ + 5 * θ * q ^ 2 ≤ Φmax)
    (hS₂ : ∑ b ∈ badSel M m.D K, ∏ i, Real.log ((gridBox M b).b i / (gridBox M b).a i) ≤ S₂)
    (hbad : 5 * q * S₂ + κ * ((gridSel M K).card * Φmax + (badSel M m.D K).card * (5 * q)) ≤
      η * Sieve.normConst / 8)
    {N : ℕ} (hN : 1 < N) (md X : (Fin r → ℕ) → ℝ)
    (hXl : ∀ b ∈ gridSel M K ∪ badSel M m.D K,
      X b ≤ (∏ i, Real.log ((gridBox M b).b i / (gridBox M b).a i)) + κ)
    (hmdG : ∀ b ∈ gridSel M K, md b ≤ X b * (4 / Sieve.normConst * singularFactor N /
      Real.log N) * goodPhi (m.T (tbase M b) - ∑ i, (gridBox M b).b i - 3 * μ)
        (m.z (tbase M b) - 3 * μ) ρ θ (bdBudget n m₀ η₂) (1 / q))
    (hmdB : ∀ b ∈ badSel M m.D K, md b ≤ X b * (4 / Sieve.normConst * singularFactor N /
      Real.log N) * (5 * q)) :
    ∑ b ∈ gridSel M K ∪ badSel M m.D K, md b ≤
      (markedDensity F m.D m.z m.T + η) * singularFactor N / Real.log N := by
  have hnc := Sieve.normConst_pos
  have hh := hreg.h_pos
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN)
  have hSF := singularFactor_pos' N
  set β := bdBudget n m₀ η₂
  have hβ0 : 0 ≤ β := by
    simp only [β, bdBudget]
    exact Finset.sum_nonneg fun j _ => by positivity
  set A := 4 / Sieve.normConst * singularFactor N / Real.log N
  have hA : 0 ≤ A := by positivity
  have hdisj : Disjoint (gridSel M K) (badSel M m.D K) :=
    Finset.disjoint_right.mpr fun b hb => (Finset.mem_filter.mp hb).2.2
  set Φ : (Fin r → ℕ) → ℝ := fun b => goodPhi (m.T (tbase M b) - ∑ i, (gridBox M b).b i - 3 * μ)
    (m.z (tbase M b) - 3 * μ) ρ θ β (1 / q)
  have hPB := fun b (hb : b ∈ gridSel M K) =>
    good_Phi_bounds hreg hc hparam hKD hM hb hq hm₀ hn hμ hμh hqμ hm₀μ hMμ hδ₁ hρ hθ hθ2 hβ0
      hη₁ hBV (hunif b hb) hΦmax
  set E := η₁ + (θ * Sieve.normConst / h * 2 + 4 * ρ / h + 4 * q * β + 5 * θ * q ^ 2)
  have hE0 : 0 ≤ E := by positivity
  obtain ⟨hI, hI0, hJ, hmd⟩ := upperIntegrand_proved F f r m h c hFf hreg hc hparam
  have hS1 := good_sum_le gridIntegralUpper_proved upperIntegrand_proved hFf hreg hc hparam hKD
    hKc hM Φ hE0 fun b hb t ht => (hPB b hb).2.2 t ht
  have hq0 : (0 : ℝ) ≤ q := by positivity
  have hfd := fam_density (gridSel M K) (badSel M m.D K) hdisj md X _ Φ hA hκ.le hXl
    (fun b hb => (hPB b hb).1) (fun b hb => (hPB b hb).2.1) (by positivity : (0 : ℝ) ≤ 5 * q)
    hmdG hmdB hS1 hS₂
  refine hfd.trans ?_
  set I := ∫ t in m.D, termIntegrand Sieve.vF m t
  set J := ∫ t in m.D, (1 / ∏ i, t i)
  have hJ0 : 0 ≤ J := setIntegral_nonneg hreg.measurable fun t ht => by
    have := (hreg.mem t ht).2
    have : 0 < ∏ i, t i := Finset.prod_pos fun i _ => by linarith [(this i).1]
    positivity
  have hEJ : E * J ≤ η * Sieve.normConst / 8 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hJ0) hE
    show η₁ + _ ≤ _; linarith
  have key : Sieve.normConst * I + E * J + 5 * q * S₂ +
      κ * ((gridSel M K).card * Φmax + (badSel M m.D K).card * (5 * q)) ≤
      Sieve.normConst * I + η * Sieve.normConst / 4 := by linarith
  rw [hmd]
  calc A * (Sieve.normConst * I + E * J + 5 * q * S₂ +
        κ * ((gridSel M K).card * Φmax + (badSel M m.D K).card * (5 * q))) ≤
      A * (Sieve.normConst * I + η * Sieve.normConst / 4) := mul_le_mul_of_nonneg_left key hA
    _ = (4 * I + η) * singularFactor N / Real.log N := by
        simp only [A]; field_simp

-- PLACEHOLDER_C1

end Goldbach1745928.V7.Transfer
