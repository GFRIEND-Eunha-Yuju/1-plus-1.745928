import Goldbach1745928.V7.Upper.BoxCover4

/-!
# BoxCover, part 5: counting reduction and the elementary asymptotics

* `card_productTuples_le_goodTuples`: `(p, ℓ) ↦ ℓ` is injective on `productTuples`;
* the counts of integers in the two exceptional ranges (`∏ ℓ` small, `∏ ℓ`
  within a factor `r^k` of `N`);
* the number of grid boxes is polylogarithmic;
* the eventual inequalities used in the assembly.
-/

open Finset MeasureTheory Set Filter

namespace Goldbach1745928.V7.Upper.BoxCover

open Transfer

/-- Labelled prime tuples with product `< N`, prime complement, exponents in `S`. -/
noncomputable def goodTuples (k : ℕ) (S : Set (Fin k → ℝ)) (N : ℕ) : Finset (Fin k → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin k => range N).filter fun ℓ =>
    (∀ i, (ℓ i).Prime) ∧ (∏ i, ℓ i) < N ∧ (N - ∏ i, ℓ i).Prime ∧ exponentVector N ℓ ∈ S

theorem card_productTuples_le_goodTuples (k : ℕ) (S : Set (Fin k → ℝ)) (N : ℕ) :
    (productTuples k S N).card ≤ (goodTuples k S N).card := by
  classical
  apply Finset.card_le_card_of_injOn Prod.snd
  · intro x hx
    unfold productTuples at hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Fintype.mem_piFinset] at hx
    obtain ⟨⟨hx1, -⟩, hp, hℓ, hprod, hS⟩ := hx
    have hlt : N - x.1 < N := by have := hp.pos; omega
    have hpos : 0 < ∏ i, x.2 i := Finset.prod_pos fun i _ => (hℓ i).pos
    unfold goodTuples
    simp only [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun i => lt_of_le_of_lt
      (Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) (hprod ▸ hlt),
      hℓ, hprod ▸ hlt, ?_, hS⟩
    rw [hprod, Nat.sub_sub_self hx1.le]
    exact hp
  · intro x hx y hy hxy
    unfold productTuples at hx hy
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Fintype.mem_piFinset] at hx hy
    have h1 : x.1 = y.1 := by
      have e1 := hx.2.2.2.1
      have e2 := hy.2.2.2.1
      rw [hxy] at e1
      have := hx.1.1
      have := hy.1.1
      omega
    exact Prod.ext h1 hxy

theorem card_filter_lt_le (N : ℕ) {X : ℝ} (hX : 0 ≤ X) :
    (((range N).filter fun n : ℕ => (n : ℝ) < X).card : ℝ) ≤ X + 1 := by
  have hsub : ((range N).filter fun n : ℕ => (n : ℝ) < X) ⊆ range ⌈X⌉₊ := by
    intro n hn
    rw [Finset.mem_filter] at hn
    exact Finset.mem_range.2 (Nat.lt_ceil.2 hn.2)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  calc (((range N).filter fun n : ℕ => (n : ℝ) < X).card : ℝ) ≤ (⌈X⌉₊ : ℝ) := by
        exact_mod_cast hc
    _ ≤ X + 1 := (Nat.ceil_lt_add_one hX).le

theorem card_filter_gt_le (N k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hkδ : k * δ ≤ 1) :
    (((range N).filter fun n : ℕ => (N : ℝ) < (1 + δ) ^ k * (n : ℝ)).card : ℝ) ≤ k * δ * N + 1 := by
  have hkey : (1 - k * δ) * (1 + δ) ^ k ≤ 1 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hδ1 : δ ≤ 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) k
    calc (1 - k * δ) * (1 + δ) ^ k ≤ (1 - δ) ^ k * (1 + δ) ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (1 : ℝ) + k * -δ = 1 - k * δ := by ring
          rw [this, ← sub_eq_add_neg] at hb; exact hb
      _ = (1 - δ ^ 2) ^ k := by rw [← mul_pow]; ring
      _ ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  set c := ⌈(N : ℝ) * (1 - k * δ)⌉₊
  have hsub : ((range N).filter fun n : ℕ => (N : ℝ) < (1 + δ) ^ k * (n : ℝ)) ⊆ Ico c N := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rw [Finset.mem_Ico]
    refine ⟨Nat.ceil_le.2 ?_, hn.1⟩
    have h0 : (0 : ℝ) ≤ 1 - k * δ := by linarith
    have hN0 : (0 : ℝ) ≤ N := by positivity
    calc (N : ℝ) * (1 - k * δ) ≤ (1 + δ) ^ k * n * (1 - k * δ) :=
          mul_le_mul_of_nonneg_right hn.2.le h0
      _ = n * ((1 - k * δ) * (1 + δ) ^ k) := by ring
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = n := mul_one _
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hc
  have hc' : ((N - c : ℕ) : ℝ) ≤ k * δ * N := by
    rcases le_total c N with h | h
    · rw [Nat.cast_sub h]
      have := Nat.le_ceil ((N : ℝ) * (1 - k * δ))
      nlinarith
    · rw [Nat.sub_eq_zero_of_le h]
      push_cast
      positivity
  calc _ ≤ ((N - c : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ _ := by linarith

theorem boxes_count_le (k A : ℕ) {L : ℝ} (hL : 3 ≤ L) :
    (L / Real.log (1 + 1 / L ^ A) + 1) ^ k ≤ L ^ (((A + 2) * k : ℕ) : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hLA : 1 ≤ L ^ A := one_le_pow₀ (by linarith)
  set δ := 1 / L ^ A with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by positivity)]; exact hLA
  have hlog : δ / 2 ≤ Real.log (1 + δ) := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + δ by linarith)
    have e : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp; ring
    rw [e] at this
    refine le_trans ?_ this
    exact div_le_div_of_nonneg_left hδ0.le (by linarith) (by linarith)
  have hlogpos : 0 < Real.log (1 + δ) := by linarith
  have h1 : L / Real.log (1 + δ) ≤ 2 * L ^ (A + 1) := by
    rw [div_le_iff₀ hlogpos]
    have : L ^ (A + 1) * δ = L := by rw [hδ, pow_succ]; field_simp
    nlinarith
  have hLA1 : 1 ≤ L ^ (A + 1) := one_le_pow₀ (by linarith)
  have h2 : L / Real.log (1 + δ) + 1 ≤ L ^ (A + 2) := by
    have : L ^ (A + 2) = L * L ^ (A + 1) := by ring
    nlinarith
  rw [Real.rpow_natCast, pow_mul]
  exact pow_le_pow_left₀ (by positivity) h2 k

theorem ef_alg {C c ε x l : ℝ} (k : ℕ) (hc : 0 < c) (hx : 0 < x) (hl : 0 < l)
    (h1 : C / (c ^ k * l ^ 2) ≤ ε / 2) (h2 : l ^ (k + 2) / x ≤ ε * c ^ k / 4) :
    (C * x / l ^ (k + 4) + 2) * (l / c) ^ k ≤ ε * (x / l ^ 2) := by
  have hck : 0 < c ^ k := pow_pos hc k
  have e : (C * x / l ^ (k + 4) + 2) * (l / c) ^ k =
      (C / (c ^ k * l ^ 2) + 2 * (l ^ (k + 2) / x) / c ^ k) * (x / l ^ 2) := by
    rw [div_pow]
    field_simp
    ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have : 2 * (l ^ (k + 2) / x) / c ^ k ≤ ε / 2 := by
    rw [div_le_iff₀ hck]; linarith
  linarith

theorem ef_real (k : ℕ) {κ η ε : ℝ} (hκ : 0 < κ) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, 3 ≤ Real.log x ∧ (k : ℝ) * (1 / Real.log x ^ (k + 4)) ≤ 1 ∧
      1 / Real.log x ≤ η ∧ 2 * x ^ κ ≤ x ^ (2 * κ) ∧
      ((2 ^ k + k) * x / Real.log x ^ (k + 4) + 2) * (Real.log x / Real.log 2) ^ k ≤
        ε * (x / Real.log x ^ 2) := by
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C : ℝ := 2 ^ k + k
  set M : ℝ := max (max 3 k) (max (1 / η) (C / (Real.log 2 ^ k * (ε / 2)) + 1))
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop M
  have hrp := (tendsto_rpow_atTop hκ).eventually_ge_atTop 2
  have hlim := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (k + 2) one_ne_zero).eventually
    (ge_mem_nhds (show (0 : ℝ) < ε * Real.log 2 ^ k / 4 by positivity))
  filter_upwards [hlog, hrp, hlim, eventually_gt_atTop 0] with x hx1 hx2 hx3 hx0
  simp only [one_mul, add_zero] at hx3
  set l := Real.log x
  have hM3 : 3 ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx1
  have hMk : (k : ℝ) ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx1
  have hMη : 1 / η ≤ l := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx1
  have hMC : C / (Real.log 2 ^ k * (ε / 2)) + 1 ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx1
  have hl0 : 0 < l := by linarith
  refine ⟨hM3, ?_, ?_, ?_, ?_⟩
  · have : l ≤ l ^ (k + 4) := le_self_pow₀ (by linarith) (by omega)
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  · rw [div_le_iff₀ hl0]
    rw [div_le_iff₀ hη] at hMη
    linarith
  · rw [show 2 * κ = κ + κ by ring, Real.rpow_add hx0]
    nlinarith [Real.rpow_pos_of_pos hx0 κ]
  · apply ef_alg k hc hx0 hl0 _ hx3
    have hl2 : l ≤ l ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
    have hck : 0 < Real.log 2 ^ k := pow_pos hc k
    rw [div_le_iff₀ (by positivity)]
    have hC : C ≤ (l - 1) * (Real.log 2 ^ k * (ε / 2)) := by
      have h := hMC
      rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)] at h
      exact h
    nlinarith [mul_pos hck hε]

/-- The eventual elementary inequalities. -/
theorem eventually_facts (k : ℕ) (_hk : 1 ≤ k) {κ η ε : ℝ} (hκ : 0 < κ) (hη : 0 < η)
    (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ N ≥ N₀,
      2 ≤ N ∧ 3 ≤ Real.log N ∧ (k : ℝ) * (1 / Real.log N ^ (k + 4)) ≤ 1 ∧
      1 / Real.log N ≤ η ∧ 2 * (N : ℝ) ^ κ ≤ (N : ℝ) ^ (2 * κ) ∧
      ((2 ^ k + k) * N / Real.log N ^ (k + 4) + 2) * (Real.log N / Real.log 2) ^ k ≤
        ε * (N / Real.log N ^ 2) := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (ef_real k hκ hη hε)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h.and (eventually_ge_atTop 2))
  exact ⟨N₀, fun N hN => ⟨(hN₀ N hN).2, (hN₀ N hN).1⟩⟩

end Goldbach1745928.V7.Upper.BoxCover
