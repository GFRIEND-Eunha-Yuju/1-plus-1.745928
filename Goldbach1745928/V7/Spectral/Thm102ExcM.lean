import Goldbach1745928.V7.Spectral.Thm102Exc
import Goldbach1745928.V7.Spectral.ExceptionalAbel

/-!
# Spectral layer, Theorem 10.2: `m`-side of the exceptional part (owner: yuju)

The `m`-coefficients of a block are `conj(phaseM j k m) = m^{-iω(j+k)/2}`.  Abel summation
(spec2's `abel_lin`) in squared, spectrally weighted form (`abel_sq_family`) reduces the
twisted sums to the interval sums of Lichtman Theorem 9.5, at the cost `(1 + |τ| H)²`,
`H = ∑_{a<i<N₁} 1/i`.
-/

noncomputable section

open Finset ComplexConjugate Complex
open scoped Classical

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- `(x₀ + S)² ≤ (1 + C)(x₀² + T)` when `S² ≤ C T`. -/
lemma sq_add_le_of_cs {x0 S C T : ℝ} (hC : 0 ≤ C) (hT : 0 ≤ T) (hS : S ^ 2 ≤ C * T) :
    (x0 + S) ^ 2 ≤ (1 + C) * (x0 ^ 2 + T) := by
  rcases hC.lt_or_eq with hC' | hC'
  · have h1 : 2 * C * x0 * S ≤ C ^ 2 * x0 ^ 2 + C * T := by nlinarith [sq_nonneg (C * x0 - S)]
    have h2 : 2 * x0 * S ≤ C * x0 ^ 2 + T := by
      by_contra h; push Not at h
      have := mul_lt_mul_of_pos_left h hC'
      nlinarith
    nlinarith
  · subst hC'
    have : S = 0 := by nlinarith [sq_nonneg S]
    subst this; nlinarith [sq_nonneg x0]

/-- Squared Abel bound with the twist `n^{iτ}`. -/
lemma abel_sq (v : ℕ → ℂ) {a N1 : ℕ} (ha : 1 ≤ a) (h : a < N1) (τ : ℝ) :
    ‖∑ n ∈ Ioc a N1, ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * v n‖ ^ 2 ≤
      (1 + |τ| * ∑ i ∈ Ioc a (N1 - 1), (1 / (i : ℝ))) *
        (‖∑ k ∈ Ioc a N1, v k‖ ^ 2 +
          ∑ i ∈ Ioc a (N1 - 1), |τ| * (1 / (i : ℝ)) * ‖∑ k ∈ Ioc a i, v k‖ ^ 2) := by
  have hab := abel_lin v ha h τ
  set c : ℕ → ℝ := fun i => |τ| * (1 / (i : ℝ))
  have hc : ∀ i, 0 ≤ c i := fun i => by positivity
  have e1 : ∑ i ∈ Ioc a (N1 - 1), |τ| / i * ‖∑ k ∈ Ioc a i, v k‖ =
      ∑ i ∈ Ioc a (N1 - 1), c i * ‖∑ k ∈ Ioc a i, v k‖ :=
    Finset.sum_congr rfl fun i _ => by simp only [c]; ring
  rw [e1] at hab
  have e2 : |τ| * ∑ i ∈ Ioc a (N1 - 1), (1 / (i : ℝ)) = ∑ i ∈ Ioc a (N1 - 1), c i := by
    rw [Finset.mul_sum]
  rw [e2]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Ioc a (N1 - 1)) (fun i => Real.sqrt (c i))
    (fun i => Real.sqrt (c i) * ‖∑ k ∈ Ioc a i, v k‖)
  have e3 : ∀ i, Real.sqrt (c i) * (Real.sqrt (c i) * ‖∑ k ∈ Ioc a i, v k‖) =
      c i * ‖∑ k ∈ Ioc a i, v k‖ := fun i => by
    rw [← mul_assoc, Real.mul_self_sqrt (hc i)]
  have e4 : ∀ i, Real.sqrt (c i) ^ 2 = c i := fun i => Real.sq_sqrt (hc i)
  have e5 : ∀ i, (Real.sqrt (c i) * ‖∑ k ∈ Ioc a i, v k‖) ^ 2 =
      c i * ‖∑ k ∈ Ioc a i, v k‖ ^ 2 := fun i => by rw [mul_pow, e4]
  simp_rw [e3, e4, e5] at hcs
  have h0 : 0 ≤ ‖∑ n ∈ Ioc a N1, ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * v n‖ := norm_nonneg _
  calc ‖∑ n ∈ Ioc a N1, ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * v n‖ ^ 2
      ≤ (‖∑ k ∈ Ioc a N1, v k‖ + ∑ i ∈ Ioc a (N1 - 1), c i * ‖∑ k ∈ Ioc a i, v k‖) ^ 2 :=
        pow_le_pow_left₀ h0 hab 2
    _ ≤ _ := sq_add_le_of_cs (Finset.sum_nonneg fun i _ => hc i)
        (Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)) hcs

/-- **Weighted squared Abel bound for a family**: if every interval sum satisfies
`∑_k w_k ‖∑_{a<n≤i} v_k(n)‖² ≤ B`, the twisted sums satisfy it with `(1 + |τ| H)²`. -/
theorem abel_sq_family {ι : Type*} (K : Finset ι) (w : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (v : ι → ℕ → ℂ) {a N1 : ℕ} (ha : 1 ≤ a) (h : a < N1) (τ : ℝ) {B : ℝ}
    (hB : ∀ i, a < i → i ≤ N1 → ∑ k ∈ K, w k * ‖∑ n ∈ Ioc a i, v k n‖ ^ 2 ≤ B) :
    ∑ k ∈ K, w k * ‖∑ n ∈ Ioc a N1, ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * v k n‖ ^ 2 ≤
      (1 + |τ| * ∑ i ∈ Ioc a (N1 - 1), (1 / (i : ℝ))) ^ 2 * B := by
  set H := 1 + |τ| * ∑ i ∈ Ioc a (N1 - 1), (1 / (i : ℝ))
  have hH : 0 ≤ H := by positivity
  have step : ∑ k ∈ K, w k * ‖∑ n ∈ Ioc a N1, ((n : ℕ) : ℂ) ^ ((τ : ℂ) * I) * v k n‖ ^ 2 ≤
      H * (∑ k ∈ K, w k * ‖∑ n ∈ Ioc a N1, v k n‖ ^ 2 +
        ∑ i ∈ Ioc a (N1 - 1), |τ| * (1 / (i : ℝ)) *
          ∑ k ∈ K, w k * ‖∑ n ∈ Ioc a i, v k n‖ ^ 2) := by
    calc _ ≤ ∑ k ∈ K, w k * (H * (‖∑ n ∈ Ioc a N1, v k n‖ ^ 2 +
          ∑ i ∈ Ioc a (N1 - 1), |τ| * (1 / (i : ℝ)) * ‖∑ n ∈ Ioc a i, v k n‖ ^ 2)) :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left (abel_sq (v k) ha h τ) (hw k)
      _ = _ := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm (s := Ioc a (N1 - 1)) (t := K), mul_add, Finset.mul_sum,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun i _ => by ring
  refine step.trans ?_
  have hB' : ∀ i ∈ Ioc a (N1 - 1), |τ| * (1 / (i : ℝ)) *
      ∑ k ∈ K, w k * ‖∑ n ∈ Ioc a i, v k n‖ ^ 2 ≤ |τ| * (1 / (i : ℝ)) * B := by
    intro i hi
    have hi' := Finset.mem_Ioc.mp hi
    exact mul_le_mul_of_nonneg_left (hB i hi'.1 (by omega)) (by positivity)
  have := add_le_add (hB N1 h le_rfl) (Finset.sum_le_sum hB')
  calc H * (_ + _) ≤ H * (B + ∑ i ∈ Ioc a (N1 - 1), |τ| * (1 / (i : ℝ)) * B) :=
        mul_le_mul_of_nonneg_left this hH
    _ = H ^ 2 * B := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; simp only [H]; ring

/-- `conj (y^{iτ})` at `y = √m` is `m^{-iτ/2}`. -/
lemma conj_eT_sqrt (τ : ℝ) {m : ℕ} (hm : 0 < m) :
    conj (eT τ (Real.sqrt m)) = ((m : ℕ) : ℂ) ^ (((-τ / 2 : ℝ) : ℂ) * I) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hm.ne'), eT, ← Complex.exp_conj]
  congr 1
  rw [Real.log_sqrt hm'.le, ← Complex.ofReal_natCast, ← Complex.ofReal_log hm'.le]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- `dyadic M = Ioc ⌊M⌋ ⌊2M⌋` with `1 ≤ ⌊M⌋ < ⌊2M⌋` for `M ≥ 1`. -/
lemma floor_lt_floor_two {M : ℝ} (hM : 1 ≤ M) : 1 ≤ ⌊M⌋₊ ∧ ⌊M⌋₊ < ⌊2 * M⌋₊ := by
  refine ⟨Nat.le_floor (by simpa using hM), ?_⟩
  have h1 : (⌊M⌋₊ : ℝ) + 1 ≤ 2 * M := by linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ M)]
  have : ⌊M⌋₊ + 1 ≤ ⌊2 * M⌋₊ := Nat.le_floor (by push_cast; exact h1)
  omega

/-- **Exceptional `m`-side, twisted** (`M ≥ 1`): from interval bounds (Theorem 9.5 shape) to
the twisted coefficients `conj(eT τ (√m))`, over a finite set of levels. -/
theorem excM_twist {D : SpectralFamily} (Qs : Finset ℕ) (F : (q : ℕ) → Finset (D q).MaassIdx)
    {M X : ℝ} (hM : 1 ≤ M) (hX : 0 ≤ X) (τ : ℝ) {B : ℝ}
    (h95 : ∀ N₁ : ℝ, M < N₁ → N₁ ≤ 2 * M →
      ∑ q ∈ Qs, ∑ j ∈ (F q).filter (fun j => (D q).IsExceptional j),
        X ^ (4 * ((D q).κ j).im) * ‖∑ n ∈ Ioc ⌊M⌋₊ ⌊N₁⌋₊, (D q).ρ j 1 n‖ ^ 2 ≤ B) :
    ∑ q ∈ Qs, ∑ j ∈ (F q).filter (fun j => (D q).IsExceptional j),
        X ^ (4 * ((D q).κ j).im) *
          ‖maassLin (D q) j 1 M (fun m => conj (eT τ (Real.sqrt m)))‖ ^ 2 ≤
      (1 + |-τ / 2| * ∑ i ∈ Ioc ⌊M⌋₊ (⌊2 * M⌋₊ - 1), (1 / (i : ℝ))) ^ 2 * B := by
  obtain ⟨ha, hlt⟩ := floor_lt_floor_two hM
  set K := Qs.sigma (fun q => (F q).filter (fun j => (D q).IsExceptional j))
  set w : (Σ q, (D q).MaassIdx) → ℝ := fun p => X ^ (4 * ((D p.1).κ p.2).im)
  have hw : ∀ p, 0 ≤ w p := fun p => Real.rpow_nonneg hX _
  set v : (Σ q, (D q).MaassIdx) → ℕ → ℂ := fun p n => (D p.1).ρ p.2 1 n
  have key := abel_sq_family K w hw v ha hlt (-τ / 2) (B := B) (fun i hi1 hi2 => by
    have := h95 (i : ℝ) (by
      have := Nat.lt_floor_add_one M
      have : (⌊M⌋₊ : ℝ) + 1 ≤ i := by exact_mod_cast hi1
      linarith) (by
      have : (i : ℝ) ≤ ⌊2 * M⌋₊ := by exact_mod_cast hi2
      linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * M)])
    rw [Nat.floor_natCast] at this
    rw [Finset.sum_sigma]; exact this)
  rw [Finset.sum_sigma] at key
  refine le_trans (le_of_eq ?_) key
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [w, v]
  congr 2
  refine congrArg norm ?_
  unfold maassLin dyadic
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm0 : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
  show conj (eT τ (Real.sqrt m)) * _ = _
  rw [conj_eT_sqrt τ hm0]

end Thm102S

end Goldbach1745928.V7.Spectral
