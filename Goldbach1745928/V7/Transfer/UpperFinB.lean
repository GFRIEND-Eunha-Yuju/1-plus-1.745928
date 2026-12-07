import Goldbach1745928.V7.Transfer.UpperFinA

/-!
# Upper certificate (A): geometry and legality of good and bad mark boxes

`good_geom`: a good grid box `b ∈ gridSel M K` has base point `tbase M b ∈ K` with
corners `a = t - 2/M`, `b = t - 1/M`.
`good_box_ok`, `bad_box_ok`: `box_ok` specialised to the final parameters.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem ofFn_add_sum {r : ℕ} (B : EBox r) (τ : ℝ) :
    (List.ofFn fun i => B.b i + τ).sum = ∑ i, B.b i + r * τ := by
  rw [List.sum_ofFn, Finset.sum_add_distrib]
  simp

theorem good_geom {r : ℕ} {M : ℕ} (hM : 0 < M) {K : Set (Fin r → ℝ)} {b : Fin r → ℕ}
    (hb : b ∈ gridSel M K) :
    tbase M b ∈ K ∧ (gridBox M b).set ⊆ K ∧
      ∀ i, (gridBox M b).a i = tbase M b i - 2 / M ∧ (gridBox M b).b i = tbase M b i - 1 / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨gridSel_sub hb fun i => ⟨?_, le_rfl⟩, gridBox_set_sub hM hb, fun i => ⟨?_, ?_⟩⟩
  · exact div_le_div_of_nonneg_right (by linarith) hM'.le
  · simp only [gridBox, tbase]; field_simp; ring
  · simp only [gridBox, tbase]; field_simp; ring

theorem sum_b_good {r : ℕ} {M : ℕ} (hM : 0 < M) {K : Set (Fin r → ℝ)} {b : Fin r → ℕ}
    (hb : b ∈ gridSel M K) :
    ∑ i, (gridBox M b).b i = ∑ i, tbase M b i - r / M := by
  rw [Finset.sum_congr rfl fun i _ => ((good_geom hM hb).2.2 i).2, Finset.sum_sub_distrib]
  simp [div_eq_mul_inv]

theorem sum_b_bad {r : ℕ} {M : ℕ} (hM : 0 < M) {b : Fin r → ℕ} {x : Fin r → ℝ}
    (hx : x ∈ (gridBox M b).set) :
    ∑ i, (gridBox M b).b i ≤ ∑ i, x i + r / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have : ∀ i, (gridBox M b).b i ≤ x i + 1 / M := fun i => by
    have h1 := (hx i).1
    simp only [gridBox] at h1 ⊢
    rw [add_div]; linarith
  calc ∑ i, (gridBox M b).b i ≤ ∑ i, (x i + 1 / M) := Finset.sum_le_sum fun i _ => this i
    _ = _ := by rw [Finset.sum_add_distrib]; simp [div_eq_mul_inv]

theorem gridBox_b_nonneg {r : ℕ} (M : ℕ) (b : Fin r → ℕ) (i : Fin r) : 0 ≤ (gridBox M b).b i := by
  simp only [gridBox]; positivity

theorem inv_n_le {q m₀ n : ℕ} (hq : 1 ≤ q) (hm₀ : 1 ≤ m₀) (hn : n = q * m₀) {μ : ℝ}
    (hm₀μ : 2 / (m₀ : ℝ) ≤ μ / 6) :
    1 / (n : ℝ) ≤ μ / 12 ∧ ((q : ℝ) + 1) * (1 / n) ≤ μ / 6 ∧ 0 < (n : ℝ) := by
  subst hn
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hm' : (1 : ℝ) ≤ m₀ := by exact_mod_cast hm₀
  push_cast
  have hpos : (0 : ℝ) < q * m₀ := by positivity
  refine ⟨?_, ?_, hpos⟩
  · rw [div_le_iff₀ hpos]
    have : 2 ≤ μ / 6 * m₀ := by rwa [div_le_iff₀ (by linarith)] at hm₀μ
    nlinarith
  · rw [mul_one_div, div_le_iff₀ hpos]
    have : 2 ≤ μ / 6 * m₀ := by rwa [div_le_iff₀ (by linarith)] at hm₀μ
    nlinarith

/-- Numerical facts of a good box. -/
theorem good_vals {r q m₀ n M : ℕ} {m : MarkedTerm r} {h c μ : ℝ} (hreg : m.Regular h)
    (hc : 0 < c) (hparam : ∀ t ∈ m.D, (1 + c) * m.z t ≤ m.T t - ∑ i, t i)
    {K : Set (Fin r → ℝ)} (hKD : K ⊆ m.D) (hM : 0 < M) {b : Fin r → ℕ} (hb : b ∈ gridSel M K)
    (hq : 1 ≤ q) (hm₀ : 1 ≤ m₀) (hn : n = q * m₀) (hμ : 0 < μ) (hμh : μ ≤ h / 40)
    (hqμ : 1 / (q : ℝ) ≤ μ / 16) (hm₀μ : 2 / (m₀ : ℝ) ≤ μ / 6)
    (hMμ : 2 * (r + 1) / (M : ℝ) ≤ μ) :
    let z0 := m.z (tbase M b)
    let cap0 := m.T (tbase M b) - ∑ i, (gridBox M b).b i - 3 * μ
    h / 2 ≤ z0 - 3 * μ ∧ z0 - 3 * μ ≤ 1 ∧ (m₀ : ℝ) / n ≤ z0 - 3 * μ ∧
      1 < cap0 / (z0 - 3 * μ) ∧ 0 ≤ cap0 ∧ cap0 < 3 / 5 ∧
      (∀ i, z0 - 3 * μ + 1 / n ≤ (gridBox M b).a i) ∧ (∀ i, (m₀ : ℝ) / n ≤ (gridBox M b).a i) ∧
      h ≤ z0 ∧ 40 * μ ≤ m.T (tbase M b) - ∑ i, (gridBox M b).b i := by
  intro z0 cap0
  obtain ⟨htK, -, hab⟩ := good_geom hM hb
  have htD := hKD htK
  have hh := hreg.h_pos
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨hz0, hzt⟩ := hreg.cutoff _ htD
  have hmem := (hreg.mem _ htD).2
  have hpar := hparam _ htD
  have hcap := hreg.cap_lt _ htD
  have hsb := sum_b_good hM hb
  have hst : 0 ≤ ∑ i, tbase M b i := Finset.sum_nonneg fun i _ => by linarith [(hmem i).1]
  have hr0 : (0 : ℝ) ≤ r / M := by positivity
  have hcz : 0 ≤ c * z0 := mul_nonneg hc.le (by linarith)
  obtain ⟨hin, -, hnpos⟩ := inv_n_le hq hm₀ hn hm₀μ
  have hξ : (m₀ : ℝ) / n = 1 / q := xi_eq hm₀ hn
  have h2M : 2 / (M : ℝ) ≤ μ := by
    refine le_trans ?_ hMμ
    apply div_le_div_of_nonneg_right _ hM'.le
    have : (0 : ℝ) ≤ r := by positivity
    linarith
  have hZ0 : 0 < z0 - 3 * μ := by linarith
  have hT : 40 * μ ≤ m.T (tbase M b) - ∑ i, (gridBox M b).b i := by
    rw [hsb]; nlinarith
  refine ⟨by linarith, by nlinarith, by rw [hξ]; linarith, ?_, by linarith, ?_, ?_, ?_, hz0, hT⟩
  · rw [lt_div_iff₀ hZ0]
    show 1 * (z0 - 3 * μ) < m.T (tbase M b) - ∑ i, (gridBox M b).b i - 3 * μ
    rw [hsb]
    have : 0 < c * z0 := mul_pos hc (by linarith)
    nlinarith
  · show m.T (tbase M b) - ∑ i, (gridBox M b).b i - 3 * μ < 3 / 5
    have hrM : (r : ℝ) / M ≤ μ := le_trans (div_le_div_of_nonneg_right (by linarith) hM'.le) hMμ
    rw [hsb]; linarith
  · intro i
    rw [(hab i).1]
    have := hzt i
    linarith
  · intro i
    rw [(hab i).1, hξ]
    have := hzt i
    linarith

/-- `box_ok` for a good box. -/
theorem good_box_ok {r k q m₀ n M N : ℕ} {m : MarkedTerm r} {h c μ τ δ : ℝ} (hreg : m.Regular h)
    (hc : 0 < c) (hparam : ∀ t ∈ m.D, (1 + c) * m.z t ≤ m.T t - ∑ i, t i)
    {K : Set (Fin r → ℝ)} (hKD : K ⊆ m.D) (hM : 0 < M) {b : Fin r → ℕ} (hb : b ∈ gridSel M K)
    (hq : 1 ≤ q) (hm₀ : 1 ≤ m₀) (hn : n = q * m₀) (hμ : 0 < μ) (hμh : μ ≤ h / 40)
    (hqμ : 1 / (q : ℝ) ≤ μ / 16) (hm₀μ : 2 / (m₀ : ℝ) ≤ μ / 6)
    (hMμ : 2 * (r + 1) / (M : ℝ) ≤ μ) (hτ : 0 < τ) (hτμ : ((q : ℝ) + 2 + r) * τ ≤ μ / 6)
    (hδ : 0 ≤ δ) (hN : 1 < N) (hτN : 2 ≤ (N : ℝ) ^ τ)
    (hlogN : Real.log 2 / Real.log N ≤ μ / 2)
    (hleg : LegalLevel δ k true (m.T (tbase M b) - μ)
      (List.ofFn fun i => (gridBox M b).b i + τ) (m.z (tbase M b) - μ)) :
    let Z := m.z (tbase M b) - 3 * μ
    let cN := capN N (m.T (tbase M b) - ∑ i, (gridBox M b).b i - 3 * μ)
    cN ≤ 1 ∧
    (∀ j, ∀ B ∈ SpG n m₀ Z cN j ∪ SmG n m₀ Z cN j, ∀ c : ℝ, ∀ sm : ℕ → ℝ,
      (∑ i, ((gridBox M b).append B).b i + μ / 4 ≤ 3 / 5) ∧
      (Factorable δ ((BPiece.toPiece N (μ / 4) ⟨r + j, (gridBox M b).append B, c, sm⟩).exps N) ∨
        (k = 1 ∧ ∑ i, ((gridBox M b).append B).b i + μ / 4 ≤ 1 / 2 - δ))) ∧
    (∀ j, ∀ B ∈ SpG n m₀ Z cN j, ∀ ℓ ∈ cellTuples N (((gridBox M b).append B).cells N),
      ∀ e < flLevel N (μ / 4), (∏ v, ℓ v) * e ≤ ⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊) := by
  intro Z cN
  obtain ⟨-, -, -, -, hc0, hc35, -, -, hz0, hT⟩ :=
    good_vals hreg hc hparam hKD hM hb hq hm₀ hn hμ hμh hqμ hm₀μ hMμ
  obtain ⟨hin, hqn, hnpos⟩ := inv_n_le hq hm₀ hn hm₀μ
  have hcN := capN_le hN hc0
  have hcN1 : cN ≤ 1 := by
    show capN _ _ ≤ 1; linarith
  have hsum := ofFn_add_sum (gridBox M b) τ
  have hr : (0 : ℝ) ≤ r := by positivity
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hτ' : (r : ℝ) * τ ≤ μ / 6 := by nlinarith
  have hτ'' : τ ≤ μ / 6 := by nlinarith
  have hqτ : ((q : ℝ) + 1) * τ + r * τ ≤ μ / 6 := by nlinarith
  have hn0 : 0 < n := by exact_mod_cast hnpos
  refine ⟨hcN1, box_ok (Jb := (q : ℝ) + 1) (ε := μ / 4) (μ := μ) hN hn0 hτN hτ.le hδ (gridBox M b)
    (gridBox_b_nonneg M b) hleg ?_ ?_ ?_ (by linarith) (by linarith) ?_ ?_⟩
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp; linarith
    · by_cases hjm : (j + 1) * m₀ < n
      · have : j + 1 < q := by
          rw [hn] at hjm
          by_contra hcon
          have : q * m₀ ≤ (j + 1) * m₀ := Nat.mul_le_mul_right _ (by omega)
          omega
        have : ((j : ℕ) : ℝ) + 2 ≤ q := by exact_mod_cast (show j + 2 ≤ q by omega)
        linarith
      · rw [SpG_eq_empty hn0 hcN1 hj1 hjm] at hj
        exact absurd hj (Finset.not_nonempty_empty)
  · show m.z (tbase M b) - 3 * μ + 1 / n + τ + μ / 4 + μ ≤ m.z (tbase M b) - μ
    linarith
  · rw [hsum]
    show capN _ _ + _ ≤ _
    nlinarith
  · linarith
  · rw [hsum]; linarith

/-- Numerical facts of a bad box. -/
theorem bad_vals {r q m₀ n M : ℕ} {m : MarkedTerm r} {h μ : ℝ} (hreg : m.Regular h)
    (_hM : 0 < M) {b : Fin r → ℕ} {x : Fin r → ℝ} (hx : x ∈ (gridBox M b).set ∩ m.D)
    (hq : 1 ≤ q) (hm₀ : 1 ≤ m₀) (hn : n = q * m₀) (hμ : 0 < μ) (hμh : μ ≤ h / 40)
    (hqμ : 1 / (q : ℝ) ≤ μ / 16) (hm₀μ : 2 / (m₀ : ℝ) ≤ μ / 6)
    (hMh : 1 / (M : ℝ) ≤ h / 4) :
    (∀ i, (m₀ : ℝ) / n + 1 / n ≤ (gridBox M b).a i) ∧ (∀ i, (m₀ : ℝ) / n ≤ (gridBox M b).a i) ∧
      (∀ i, h / 2 ≤ (gridBox M b).a i) := by
  have hh := hreg.h_pos
  obtain ⟨hin, -, -⟩ := inv_n_le hq hm₀ hn hm₀μ
  have hξ : (m₀ : ℝ) / n = 1 / q := xi_eq hm₀ hn
  have ha : ∀ i, h / 2 ≤ (gridBox M b).a i := fun i => by
    have h1 := (hx.1 i).2
    have h2 := ((hreg.mem _ hx.2).2 i).1
    simp only [gridBox] at h1 ⊢
    rw [add_div] at h1
    linarith
  refine ⟨fun i => ?_, fun i => ?_, ha⟩ <;> rw [hξ] <;> linarith [ha i]

/-- `box_ok` for a bad box. -/
theorem bad_box_ok {r k q m₀ n M N : ℕ} {m : MarkedTerm r} {h c μ τ δ : ℝ} (hreg : m.Regular h)
    (hc : 0 < c) (hM : 0 < M) {b : Fin r → ℕ} {x : Fin r → ℝ}
    (hx : x ∈ (gridBox M b).set ∩ m.D) {Tfb : (Fin r → ℝ) → ℝ}
    (hpar : (1 + c) * m.z x ≤ Tfb x - ∑ i, x i)
    (hq : 1 ≤ q) (hm₀ : 1 ≤ m₀) (hn : n = q * m₀) (_hμ : 0 < μ) (hμh : μ ≤ h / 40)
    (hqμ : 1 / (q : ℝ) ≤ μ / 16) (hm₀μ : 2 / (m₀ : ℝ) ≤ μ / 6)
    (hMμ : 2 * (r + 1) / (M : ℝ) ≤ μ) (hτ : 0 < τ) (hτμ : ((q : ℝ) + 2 + r) * τ ≤ μ / 6)
    (hδ : 0 ≤ δ) (hN : 1 < N) (hτN : 2 ≤ (N : ℝ) ^ τ)
    (hlogN : Real.log 2 / Real.log N ≤ μ / 2)
    (hleg : LegalLevel δ k true (Tfb x) (List.ofFn fun i => (gridBox M b).b i + τ) (m.z x / 2)) :
    let Z := (m₀ : ℝ) / n
    let cN := capN N 0
    (∀ j, ∀ B ∈ SpG n m₀ Z cN j ∪ SmG n m₀ Z cN j, ∀ c : ℝ, ∀ sm : ℕ → ℝ,
      (∑ i, ((gridBox M b).append B).b i + μ / 4 ≤ 3 / 5) ∧
      (Factorable δ ((BPiece.toPiece N (μ / 4) ⟨r + j, (gridBox M b).append B, c, sm⟩).exps N) ∨
        (k = 1 ∧ ∑ i, ((gridBox M b).append B).b i + μ / 4 ≤ 1 / 2 - δ))) ∧
    (∀ j, ∀ B ∈ SpG n m₀ Z cN j, ∀ ℓ ∈ cellTuples N (((gridBox M b).append B).cells N),
      ∀ e < flLevel N (μ / 4), (∏ v, ℓ v) * e ≤ ⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊) := by
  intro Z cN
  have hh := hreg.h_pos
  obtain ⟨hin, -, hnpos⟩ := inv_n_le hq hm₀ hn hm₀μ
  have hξ : (m₀ : ℝ) / n = 1 / q := xi_eq hm₀ hn
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hzx := (hreg.cutoff _ hx.2).1
  have hcN := capN_le hN (le_refl (0 : ℝ))
  have hsb := sum_b_bad hM hx.1
  have hr : (0 : ℝ) ≤ r := by positivity
  have hrM : (r : ℝ) / M ≤ μ / 2 := by
    have : (r : ℝ) / M ≤ 2 * (r + 1) / M / 2 := by
      rw [div_div, div_le_div_iff₀ hM' (by positivity)]; nlinarith
    linarith
  have hsum := ofFn_add_sum (gridBox M b) τ
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hτ' : (r : ℝ) * τ ≤ μ / 6 := by nlinarith
  have hτ'' : τ ≤ μ / 6 := by nlinarith
  have hcz : 0 ≤ c * m.z x := mul_nonneg hc.le (by linarith)
  have hn0 : 0 < n := by exact_mod_cast hnpos
  refine box_ok (Jb := 2) (ε := μ / 4) (μ := μ) hN hn0 hτN hτ.le hδ (gridBox M b) (gridBox_b_nonneg M b) hleg ?_ ?_ ?_
    (by linarith) (by linarith) ?_ ?_
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp
    · rw [SpG_self_empty hn0 _ hj1] at hj
      exact absurd hj (Finset.not_nonempty_empty)
  · show (m₀ : ℝ) / n + 1 / n + τ + μ / 4 + μ ≤ m.z x / 2
    rw [hξ]; linarith
  · rw [hsum]
    show capN _ _ + _ ≤ _
    nlinarith
  · linarith
  · rw [hsum]; nlinarith

theorem append_a_ge {r n m₀ : ℕ} (hn : 0 < n) {Z cap : ℝ} {Bm : EBox r} {j : ℕ} {B : EBox j}
    (hB : B ∈ SpG n m₀ Z cap j ∨ B ∈ SmG n m₀ Z cap j)
    (hm : ∀ i, (m₀ : ℝ) / n ≤ Bm.a i) : ∀ i, (m₀ : ℝ) / n ≤ (Bm.append B).a i := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hBa : ∀ i, (m₀ : ℝ) / n ≤ B.a i := by
    rcases hB with hB | hB <;>
    · obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hB
      intro i
      have := ((Finset.mem_filter.mp hidx).2.1 i)
      simp only [gridBox]
      exact div_le_div_of_nonneg_right (by exact_mod_cast this) hn'.le
  intro i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simp only [EBox.append, Fin.append_left]; exact hm i
  · simp only [EBox.append, Fin.append_right]; exact hBa i

-- PLACEHOLDER_B1

end Goldbach1745928.V7.Transfer
