import Goldbach1745928.V7.Spectral.ExceptionalLS
import Goldbach1745928.V7.Spectral.ExceptionalPartial

/-!
# Lichtman Theorem 9.5 (DI Theorem 7): skeleton and easy leaves (owner: spec2)

`excS D Q Y N b = ∑_{Q<q≤16Q} ∑_{λ_j<1/4} Y^{2t_j} |∑_{n∼N} b_n ρ_{j∞}(n)|²`
(Lichtman's `S(Q, Y, N, 0)` (9.6) with `a = b`), as a `tsum` over the whole exceptional
spectrum (finite sums over subfamilies are bounded by it, `sum_le_excS`).

Proof plan (Lichtman pp. 39–41):
* `excS_LS` (9.10): `S(Q,Y,N) ≤ C Y^θ (Q + N^{1+ε}) ‖b‖²` (large sieve, `K = 1`).
* `excS_interp`: `S(Q,Y,N) ≤ (1 + (Y/Y₁)^θ) S(Q,Y₁,N)`.
* `excS_919` (9.19): `S(Q,Y,N,1_{(N,N₁]}) ≤ C (QNY)^ε (Q + N + Y) N` (Kuznetsov at `∞`,
  Mellin inversion, Theorem 9.4).
* `excS_lemma92` (Lemma 9.2 = DI Lemma 8.1).
* `excS_partial` (partial summation, (9.23)).
* `excS_921` ((9.21), induction on `Q`), and the final assembly.
-/

noncomputable section

open Complex Finset MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.V7.Spectral

/-- The exceptional term `Y^{2t_j} |∑_{n∼N} b_n ρ_{j∞}(n)|²` (`0` off the exceptional
spectrum). -/
def excTerm {q : ℕ} (D : SpectralData q) (Y N : ℝ) (b : ℕ → ℂ) (j : D.MaassIdx) : ℝ :=
  if D.IsExceptional j then Y ^ (2 * (D.κ j).im) * ‖∑ n ∈ dyadic N, b n * D.ρ j 1 n‖ ^ 2
  else 0

/-- Lichtman's `S(Q, Y, N, 0)` (9.6) for the coefficients `b`. -/
def excS (D : SpectralFamily) (Q Y N : ℝ) (b : ℕ → ℂ) : ℝ :=
  ∑ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, ∑' j, excTerm (D q) Y N b j

lemma excTerm_nonneg {q : ℕ} (D : SpectralData q) {Y : ℝ} (hY : 0 ≤ Y) (N : ℝ)
    (b : ℕ → ℂ) (j : D.MaassIdx) : 0 ≤ excTerm D Y N b j := by
  unfold excTerm; split_ifs
  · positivity
  · exact le_rfl

lemma excS_nonneg (D : SpectralFamily) (Q : ℝ) {Y : ℝ} (hY : 0 ≤ Y) (N : ℝ) (b : ℕ → ℂ) :
    0 ≤ excS D Q Y N b :=
  Finset.sum_nonneg fun _q _ => tsum_nonneg fun j => excTerm_nonneg _ hY N b j

/-- Partial sums of the exceptional terms, by the large sieve with `K = 1`. -/
lemma excTerm_sum_le {D : SpectralFamily} (hKS : KimSarnakHyp D) {ε C : ℝ}
    (hC : ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
            ‖∑ n ∈ dyadic N, a n * (D q).ρ j σ n‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
          C * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2)
    {q : ℕ} (hq : 1 ≤ q) {Y : ℝ} (hY : 1 ≤ Y) (N : ℝ) (hN : 1 / 2 ≤ N) (b : ℕ → ℂ)
    (G : Finset (D q).MaassIdx) :
    ∑ j ∈ G, excTerm (D q) Y N b j ≤ Y ^ (7 / 32 : ℝ) *
      (C * (1 ^ 2 + 1 / q * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖b n‖ ^ 2) := by
  have hc : LichtmanCusp q 1 (1 / q) := LichtmanCusp.infty q hq
  have hG := hC q 1 (1 / q) hc 1 le_rfl N hN b G
  rw [← Finset.sum_filter_add_sum_filter_not G (fun j => (D q).IsExceptional j)]
  have h0 : ∑ j ∈ G.filter (fun j => ¬ (D q).IsExceptional j), excTerm (D q) Y N b j = 0 :=
    Finset.sum_eq_zero fun j hj => by
      unfold excTerm; rw [if_neg (Finset.mem_filter.mp hj).2]
  rw [h0, add_zero]
  have hY0 : 0 ≤ Y ^ (7 / 32 : ℝ) := by positivity
  calc ∑ j ∈ G.filter (fun j => (D q).IsExceptional j), excTerm (D q) Y N b j
      ≤ ∑ j ∈ G.filter (fun j => (D q).IsExceptional j), Y ^ (7 / 32 : ℝ) *
          (‖∑ n ∈ dyadic N, b n * (D q).ρ j 1 n‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hj' := (Finset.mem_filter.mp hj).2
        obtain ⟨_, ht0, ht, _, hcosh, hc0, hc1⟩ :=
          exc_facts (D q) (hKS.exceptional_bound q hq) j hj'
        unfold excTerm
        rw [if_pos hj', hcosh, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
        exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hY (by linarith))
          (le_div_self (by positivity) hc0 hc1) (by positivity) hY0
    _ ≤ ∑ j ∈ G.filter (fun j => ‖(D q).κ j‖ ≤ 1), Y ^ (7 / 32 : ℝ) *
          (‖∑ n ∈ dyadic N, b n * (D q).ρ j 1 n‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => by positivity
        intro j hj
        rw [Finset.mem_filter] at hj ⊢
        obtain ⟨_, _, ht, hn, _⟩ := exc_facts (D q) (hKS.exceptional_bound q hq) j hj.2
        exact ⟨hj.1, by rw [hn]; linarith⟩
    _ = Y ^ (7 / 32 : ℝ) * ∑ j ∈ G.filter (fun j => ‖(D q).κ j‖ ≤ 1),
          ‖∑ n ∈ dyadic N, b n * (D q).ρ j 1 n‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hG.trans_eq (by ring)) hY0

lemma excTerm_summable {D : SpectralFamily} (hKS : KimSarnakHyp D) (hM : MaassLS D)
    {q : ℕ} (hq : 1 ≤ q) {Y : ℝ} (hY : 1 ≤ Y) (N : ℝ) (hN : 1 / 2 ≤ N) (b : ℕ → ℂ) :
    Summable (excTerm (D q) Y N b) := by
  obtain ⟨C, hC⟩ := hM 1 one_pos
  exact summable_of_sum_le (fun j => excTerm_nonneg _ (by linarith) N b j)
    (excTerm_sum_le hKS hC hq hY N hN b)

lemma excTerm_tsum_le {D : SpectralFamily} (hKS : KimSarnakHyp D) (hM : MaassLS D) {ε C : ℝ}
    (hC : ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
            ‖∑ n ∈ dyadic N, a n * (D q).ρ j σ n‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
          C * K ^ 2 * (1 + μ * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖a n‖ ^ 2)
    {q : ℕ} (hq : 1 ≤ q) {Y : ℝ} (hY : 1 ≤ Y) (N : ℝ) (hN : 1 / 2 ≤ N) (b : ℕ → ℂ) :
    ∑' j, excTerm (D q) Y N b j ≤ Y ^ (7 / 32 : ℝ) *
      (C * (1 ^ 2 + 1 / q * N ^ (1 + ε)) * ∑ n ∈ dyadic N, ‖b n‖ ^ 2) :=
  (excTerm_summable hKS hM hq hY N hN b).tsum_le_of_sum_le (excTerm_sum_le hKS hC hq hY N hN b)

/-- A finite subfamily is bounded by the full exceptional sum. -/
lemma sum_le_tsum_excTerm {D : SpectralFamily} (hKS : KimSarnakHyp D) (hM : MaassLS D)
    {q : ℕ} (hq : 1 ≤ q) {Y : ℝ} (hY : 1 ≤ Y) (N : ℝ) (hN : 1 / 2 ≤ N) (b : ℕ → ℂ)
    (F : Finset (D q).MaassIdx) :
    ∑ j ∈ F.filter (fun j => (D q).IsExceptional j),
        Y ^ (2 * ((D q).κ j).im) * ‖∑ n ∈ dyadic N, b n * (D q).ρ j 1 n‖ ^ 2 ≤
      ∑' j, excTerm (D q) Y N b j := by
  refine le_trans (le_of_eq ?_) ((excTerm_summable hKS hM hq hY N hN b).sum_le_tsum
    (F.filter (fun j => (D q).IsExceptional j)) fun j _ => excTerm_nonneg _ (by linarith) N b j)
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold excTerm; rw [if_pos (Finset.mem_filter.mp hj).2]

lemma mem_levels {Q : ℝ} (_hQ : 0 ≤ Q) {q : ℕ} (hq : q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊) :
    1 ≤ q ∧ Q < q := by
  have h := (Finset.mem_Ioc.mp hq).1
  exact ⟨by omega, Nat.lt_of_floor_lt h⟩

lemma card_levels {Q : ℝ} (hQ : 0 ≤ Q) :
    ((Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊).card : ℝ) ≤ 16 * Q := by
  rw [Nat.card_Ioc]
  calc ((⌊16 * Q⌋₊ - ⌊Q⌋₊ : ℕ) : ℝ) ≤ (⌊16 * Q⌋₊ : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
    _ ≤ 16 * Q := Nat.floor_le (by positivity)

/-- Lichtman (9.10): `S(Q,Y,N) ≤ C Y^θ (Q + N^{1+ε}) ‖b‖²`. -/
theorem excS_LS {D : SpectralFamily} (hKS : KimSarnakHyp D) (hM : MaassLS D) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ Q N Y : ℝ, 1 ≤ Q → 1 / 2 ≤ N → 1 ≤ Y → ∀ b : ℕ → ℂ,
      excS D Q Y N b ≤ C * Y ^ (7 / 32 : ℝ) * (Q + N ^ (1 + ε)) * l2sq N b := by
  intro ε hε
  obtain ⟨C0, hC0⟩ := hM ε hε
  refine ⟨16 * max C0 0, fun Q N Y hQ hN hY b => ?_⟩
  have hl2 : 0 ≤ l2sq N b := by unfold l2sq; positivity
  have hNe : 0 ≤ N ^ (1 + ε) := by positivity
  have hYt : 0 ≤ Y ^ (7 / 32 : ℝ) := by positivity
  have hper : ∀ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, ∑' j, excTerm (D q) Y N b j ≤
      Y ^ (7 / 32 : ℝ) * (max C0 0 * (1 + N ^ (1 + ε) / Q) * l2sq N b) := by
    intro q hq
    obtain ⟨hq1, hqQ⟩ := mem_levels (by linarith) hq
    refine (excTerm_tsum_le hKS hM hC0 hq1 hY N hN b).trans ?_
    apply mul_le_mul_of_nonneg_left _ hYt
    apply mul_le_mul_of_nonneg_right _ hl2
    have h1 : 1 / (q : ℝ) * N ^ (1 + ε) ≤ N ^ (1 + ε) / Q := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left hNe (by linarith) hqQ.le
    have : 0 ≤ 1 + N ^ (1 + ε) / Q := by positivity
    calc C0 * (1 ^ 2 + 1 / (q : ℝ) * N ^ (1 + ε)) ≤ max C0 0 * (1 ^ 2 + 1 / (q : ℝ) * N ^ (1 + ε)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C0 0 * (1 + N ^ (1 + ε) / Q) := by
          apply mul_le_mul_of_nonneg_left _ (le_max_right _ _); rw [one_pow]; linarith
  unfold excS
  refine (Finset.sum_le_sum hper).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc := card_levels (Q := Q) (by linarith)
  have hX : 0 ≤ Y ^ (7 / 32 : ℝ) * (max C0 0 * (1 + N ^ (1 + ε) / Q) * l2sq N b) := by
    have := le_max_right C0 0; positivity
  calc _ ≤ 16 * Q * (Y ^ (7 / 32 : ℝ) * (max C0 0 * (1 + N ^ (1 + ε) / Q) * l2sq N b)) :=
        mul_le_mul_of_nonneg_right hc hX
    _ = 16 * max C0 0 * Y ^ (7 / 32 : ℝ) * (Q * (1 + N ^ (1 + ε) / Q)) * l2sq N b := by ring
    _ = _ := by
        congr 2; field_simp

/-- `S(Q,Y,N) ≤ (1 + (Y/Y₁)^θ) S(Q,Y₁,N)`. -/
theorem excS_interp {D : SpectralFamily} (hKS : KimSarnakHyp D) (hM : MaassLS D)
    {Q Y Y1 N : ℝ} (hQ : 0 ≤ Q) (hY : 1 ≤ Y) (hY1 : 1 ≤ Y1) (hN : 1 / 2 ≤ N) (b : ℕ → ℂ) :
    excS D Q Y N b ≤ (1 + (Y / Y1) ^ (7 / 32 : ℝ)) * excS D Q Y1 N b := by
  unfold excS
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨hq1, -⟩ := mem_levels hQ hq
  rw [← tsum_mul_left]
  refine (excTerm_summable hKS hM hq1 hY N hN b).tsum_le_tsum (fun j => ?_)
    ((excTerm_summable hKS hM hq1 hY1 N hN b).mul_left _)
  unfold excTerm
  split_ifs with hj
  · obtain ⟨_, ht0, ht, _⟩ := exc_facts (D q) (hKS.exceptional_bound q hq1) j hj
    have hY0 : 0 < Y := by linarith
    have hY10 : 0 < Y1 := by linarith
    have e : Y ^ (2 * ((D q).κ j).im) = (Y / Y1) ^ (2 * ((D q).κ j).im) *
        Y1 ^ (2 * ((D q).κ j).im) := by
      rw [Real.div_rpow hY0.le hY10.le, div_mul_cancel₀ _ (by positivity)]
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_right (rpow_le_one_add (by positivity) ht0.le (by linarith))
      (by positivity)
  · simp

/-- Indicator coefficients `1_{(a, n]}`. -/
def indC (a n : ℕ) : ℕ → ℂ := fun k => if a < k ∧ k ≤ n then 1 else 0

lemma dyadic_ind_sum {N : ℝ} (_hN : 0 ≤ N) {n : ℕ} (hn : n ≤ ⌊2 * N⌋₊) (v : ℕ → ℂ)
    (c : ℕ → ℂ) :
    ∑ k ∈ dyadic N, (if ⌊N⌋₊ < k ∧ k ≤ n then c k else 0) * v k = ∑ k ∈ Ioc ⌊N⌋₊ n, c k * v k := by
  unfold dyadic
  rw [← Finset.sum_subset (Finset.Ioc_subset_Ioc_right hn)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [if_pos (Finset.mem_Ioc.mp hk)]
  · intro k hk hk'
    rw [if_neg (by rw [Finset.mem_Ioc] at hk'; exact hk'), zero_mul]

lemma inv_sum_le_two {N : ℝ} (hN : 1 ≤ N) {N1 : ℕ} (h2 : N1 ≤ ⌊2 * N⌋₊) :
    ∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), (1 / (i : ℝ)) ≤ 2 := by
  have hfl : N < ⌊N⌋₊ + 1 := Nat.lt_floor_add_one N
  have hfl2 : (⌊2 * N⌋₊ : ℝ) ≤ 2 * N := Nat.floor_le (by positivity)
  have hb : ∀ i ∈ Ioc ⌊N⌋₊ (N1 - 1), 1 / (i : ℝ) ≤ 1 / N := by
    intro i hi
    have : (⌊N⌋₊ + 1 : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ioc.mp hi).1
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ioc]
  have hc : ((N1 - 1 - ⌊N⌋₊ : ℕ) : ℝ) ≤ N + 1 := by
    have : ((N1 - 1 - ⌊N⌋₊ : ℕ) : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) - ⌊N⌋₊ := by
      rcases Nat.lt_or_ge (N1 - 1) ⌊N⌋₊ with h | h
      · rw [Nat.sub_eq_zero_of_le h.le]; push_cast
        have : (⌊N⌋₊ : ℝ) ≤ ⌊2 * N⌋₊ := by exact_mod_cast Nat.floor_le_floor (by linarith)
        linarith
      · have hf1 : 1 ≤ ⌊N⌋₊ := Nat.le_floor (by simpa using hN)
        rw [Nat.cast_sub h, Nat.cast_sub (by omega : 1 ≤ N1)]
        have : (N1 : ℝ) ≤ ⌊2 * N⌋₊ := by exact_mod_cast h2
        linarith
    linarith
  rw [mul_one_div, div_le_iff₀ (by linarith)]
  linarith

lemma excTerm_twist_le {q : ℕ} (D : SpectralData q) {Y N : ℝ} (hY : 0 ≤ Y) (hN : 0 ≤ N)
    (τ : ℝ) {N1 : ℕ} (h1 : ⌊N⌋₊ < N1) (h2 : N1 ≤ ⌊2 * N⌋₊) (j : D.MaassIdx) :
    excTerm D Y N
        (fun k => if ⌊N⌋₊ < k ∧ k ≤ N1 then ((k : ℕ) : ℂ) ^ ((τ : ℂ) * I) else 0) j ≤
      2 * excTerm D Y N (indC ⌊N⌋₊ N1) j +
        ∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), 2 * τ ^ 2 * (∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), (1 / (i : ℝ))) *
          (1 / (i : ℝ) * excTerm D Y N (indC ⌊N⌋₊ i) j) := by
  unfold excTerm
  generalize hS : ∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), (1 / (i : ℝ)) = S
  split_ifs with hj
  · have hV : ∀ n, n ≤ ⌊2 * N⌋₊ → ∑ k ∈ dyadic N, indC ⌊N⌋₊ n k * D.ρ j 1 k =
        ∑ k ∈ Ioc ⌊N⌋₊ n, D.ρ j 1 k := by
      intro n hn
      have := dyadic_ind_sum hN hn (fun k => D.ρ j 1 k) (fun _ => 1)
      simp only [one_mul] at this
      rw [← this]; rfl
    rw [dyadic_ind_sum hN h2 (fun k => D.ρ j 1 k) (fun k => ((k : ℕ) : ℂ) ^ ((τ : ℂ) * I)),
      hV N1 h2]
    have hab := abel_twist (fun k => D.ρ j 1 k) h1 τ
    rw [hS] at hab
    have hYt : 0 ≤ Y ^ (2 * (D.κ j).im) := by positivity
    have hsum : ∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), 2 * τ ^ 2 * S *
          (1 / (i : ℝ) * (Y ^ (2 * (D.κ j).im) *
            ‖∑ n ∈ dyadic N, indC ⌊N⌋₊ i n * D.ρ j 1 n‖ ^ 2)) =
        Y ^ (2 * (D.κ j).im) * (2 * (τ ^ 2 * S) *
          ∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), ‖∑ k ∈ Ioc ⌊N⌋₊ i, D.ρ j 1 k‖ ^ 2 / i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hV i (le_trans (show i ≤ N1 by have := (Finset.mem_Ioc.mp hi).2; omega) h2)]
      ring
    rw [hsum]
    calc Y ^ (2 * (D.κ j).im) * ‖∑ k ∈ Ioc ⌊N⌋₊ N1, ((k : ℕ) : ℂ) ^ ((τ : ℂ) * I) * D.ρ j 1 k‖ ^ 2
        ≤ Y ^ (2 * (D.κ j).im) * (2 * ‖∑ k ∈ Ioc ⌊N⌋₊ N1, D.ρ j 1 k‖ ^ 2 +
          2 * (τ ^ 2 * S) *
            ∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), ‖∑ k ∈ Ioc ⌊N⌋₊ i, D.ρ j 1 k‖ ^ 2 / i) :=
          mul_le_mul_of_nonneg_left hab hYt
      _ = _ := by ring
  · simp

/-- Lichtman (9.23), partial summation: twisting `1_{(N,N₁]}` by `n^{iτ}` costs
`2 + 8τ²`. -/
theorem excS_partial {D : SpectralFamily} (hKS : KimSarnakHyp D) (hM : MaassLS D)
    {Q Y N : ℝ} (hQ : 0 ≤ Q) (hY : 1 ≤ Y) (hN : 1 ≤ N) (τ : ℝ) {N1 : ℕ}
    (h1 : ⌊N⌋₊ < N1) (h2 : N1 ≤ ⌊2 * N⌋₊) {B : ℝ}
    (hB : ∀ n : ℕ, ⌊N⌋₊ < n → n ≤ N1 → excS D Q Y N (indC ⌊N⌋₊ n) ≤ B) :
    excS D Q Y N (fun k => if ⌊N⌋₊ < k ∧ k ≤ N1 then ((k : ℕ) : ℂ) ^ ((τ : ℂ) * I) else 0) ≤
      (2 + 8 * τ ^ 2) * B := by
  have hN2 : (1 : ℝ) / 2 ≤ N := by linarith
  set S1 := ∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), (1 / (i : ℝ))
  have hS1 : S1 ≤ 2 := inv_sum_le_two hN h2
  have hS10 : 0 ≤ S1 := Finset.sum_nonneg fun i _ => by positivity
  have hB0 : 0 ≤ B := (excS_nonneg D Q (by linarith) N _).trans (hB N1 h1 le_rfl)
  have hlev : ∀ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊,
      ∑' j, excTerm (D q) Y N
        (fun k => if ⌊N⌋₊ < k ∧ k ≤ N1 then ((k : ℕ) : ℂ) ^ ((τ : ℂ) * I) else 0) j ≤
      2 * ∑' j, excTerm (D q) Y N (indC ⌊N⌋₊ N1) j +
        ∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), 2 * τ ^ 2 * S1 *
          (1 / (i : ℝ) * ∑' j, excTerm (D q) Y N (indC ⌊N⌋₊ i) j) := by
    intro q hq
    obtain ⟨hq1, -⟩ := mem_levels hQ hq
    have sm := fun b => excTerm_summable hKS hM hq1 hY N hN2 b
    have sR : Summable fun j => 2 * excTerm (D q) Y N (indC ⌊N⌋₊ N1) j +
        ∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), 2 * τ ^ 2 * S1 *
          (1 / (i : ℝ) * excTerm (D q) Y N (indC ⌊N⌋₊ i) j) :=
      ((sm _).mul_left 2).add (summable_sum fun i _ => ((sm _).mul_left _).mul_left _)
    refine ((sm _).tsum_le_tsum (fun j => excTerm_twist_le (D q) (by linarith) (by linarith)
      τ h1 h2 j) sR).trans (le_of_eq ?_)
    rw [((sm _).mul_left 2).tsum_add (summable_sum fun i _ => ((sm _).mul_left _).mul_left _),
      Summable.tsum_finsetSum fun i _ => ((sm _).mul_left _).mul_left _, tsum_mul_left]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tsum_mul_left, tsum_mul_left]
  unfold excS
  refine (Finset.sum_le_sum hlev).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hN1 := hB N1 h1 le_rfl
  have hX : ∑ i ∈ Ioc ⌊N⌋₊ (N1 - 1), 1 / (i : ℝ) *
      ∑ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, ∑' j, excTerm (D q) Y N (indC ⌊N⌋₊ i) j ≤ S1 * B := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi1 := (Finset.mem_Ioc.mp hi)
    have := hB i hi1.1 (by omega)
    unfold excS at this
    exact mul_le_mul_of_nonneg_left this (by positivity)
  unfold excS at hN1
  have hτ : 0 ≤ 2 * τ ^ 2 * S1 := by positivity
  have h3 := mul_le_mul_of_nonneg_left hX hτ
  have : 2 * τ ^ 2 * S1 * (S1 * B) ≤ 8 * τ ^ 2 * B := by
    have h4 : S1 * S1 ≤ 4 := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (mul_nonneg (sq_nonneg τ) hB0)
    nlinarith
  linarith

end Goldbach1745928.V7.Spectral
