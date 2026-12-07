import Mathlib

/-!
# Spectral layer, Theorem 10.2: ABL per spectral fiber + Cauchy–Schwarz (owner: yuju)

Plan step (d4), notes/yuju.md wave 11.  Lichtman applies Lemma 9.6 (ABL) *before*
Cauchy–Schwarz and then splits the spectral weight in an `n''`-dependent way
(`X₀ = 1 + RSn''/N` for the exceptional spectrum).  Our `ABLFactorizationHyp` is spectrally
averaged with weights depending only on a label (`κ_j`, `k`, or nothing); applying it with
the indicator of a single label value recovers the eigenspace-wise bound, which is enough.

Abstract statement: index type `J` with labels `lab : J → Λ`; `Left j` is the `n`-side
form (`ablLeft`), `P n'' j` the ABL pieces, `L j` the `m`-side form, `φ j` the spectral
weight with `‖φ j‖ ≤ Φ (lab j)` and `Φ ≤ U n'' · V n''` for every `n''`.
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- Indicator of one label value. -/
def ind {J Λ : Type} (lab : J → Λ) (x : Λ) (i : J) : ℝ := by
  classical exact if lab i = x then 1 else 0

lemma ind_nonneg {J Λ : Type} (lab : J → Λ) (x : Λ) (i : J) : 0 ≤ ind lab x i := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one {J Λ : Type} (lab : J → Λ) (x : Λ) (i : J) : ind lab x i ≤ 1 := by
  unfold ind; split_ifs <;> norm_num


lemma sum_filter_eq_ind {J Λ : Type} (lab : J → Λ) (x : Λ) (F : Finset J) (f : J → ℝ) :
    (by classical exact ∑ j ∈ F with lab j = x, f j) = ∑ j ∈ F, ind lab x j * f j := by
  classical
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold ind; split_ifs <;> simp

/-- One spectral fiber `lab j = x`: ABL with the indicator weight, then Cauchy–Schwarz. -/
lemma fiber_bound {J Λ : Type} (lab : J → Λ) (S : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (C : ℝ) (hC : 0 ≤ C) (Left : J → ℂ) (P : ℕ → J → ℂ) (L φ : J → ℂ) (Φ : Λ → ℝ)
    (U V : ℕ → Λ → ℝ) (_hU : ∀ n y, 0 ≤ U n y) (hV : ∀ n y, 0 ≤ V n y)
    (hφ : ∀ j, ‖φ j‖ ≤ Φ (lab j)) (x : Λ) (hx : 0 < Φ x)
    (hΦ : ∀ n ∈ S, Φ x ≤ U n x * V n x)
    (hsum : ∀ n ∈ S, Summable (fun i => V n (lab i) ^ 2 * ‖P n i‖ ^ 2))
    (hABL : (∀ n ∈ S, Summable (fun i => ind lab x i * ‖P n i‖ ^ 2)) →
      Summable (fun i => ind lab x i * ‖Left i‖ ^ 2) ∧
      Real.sqrt (∑' i, ind lab x i * ‖Left i‖ ^ 2) ≤
        C * ∑ n ∈ S, c n * Real.sqrt (∑' i, ind lab x i * ‖P n i‖ ^ 2))
    (F : Finset J) :
    (by classical exact ∑ j ∈ F with lab j = x, ‖φ j‖ * ‖L j‖ * ‖Left j‖) ≤
      C * ∑ n ∈ S, c n * ((U n x * Real.sqrt (∑ j ∈ F, ind lab x j * ‖L j‖ ^ 2)) *
        (V n x * Real.sqrt (∑' i, ind lab x i * ‖P n i‖ ^ 2))) := by
  classical
  have hVpos : ∀ n ∈ S, 0 < V n x := by
    intro n hn
    rcases (hV n x).lt_or_eq with h | h
    · exact h
    · have := hΦ n hn; rw [← h, mul_zero] at this; linarith
  have hind : ∀ n ∈ S, Summable (fun i => ind lab x i * ‖P n i‖ ^ 2) := by
    intro n hn
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (ind_nonneg _ _ _) (sq_nonneg _))
      (fun i => ?_) ((hsum n hn).mul_left ((V n x ^ 2)⁻¹))
    have hv2 : 0 < V n x ^ 2 := pow_pos (hVpos n hn) 2
    unfold ind; split_ifs with h
    · rw [h, one_mul, ← mul_assoc, inv_mul_cancel₀ hv2.ne', one_mul]
    · rw [zero_mul]; exact mul_nonneg (inv_nonneg.mpr hv2.le) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  obtain ⟨hsL, hb⟩ := hABL hind
  set A := ∑ j ∈ F, ind lab x j * ‖L j‖ ^ 2
  -- fiber ≤ Φ x · ∑_{fiber} ‖L‖‖Left‖
  have h1 : ∑ j ∈ F with lab j = x, ‖φ j‖ * ‖L j‖ * ‖Left j‖ ≤
      Φ x * ∑ j ∈ F with lab j = x, ‖L j‖ * ‖Left j‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj' := (Finset.mem_filter.mp hj).2
    have := hφ j; rw [hj'] at this
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have h2 : ∑ j ∈ F with lab j = x, ‖L j‖ * ‖Left j‖ ≤
      Real.sqrt A * Real.sqrt (∑' i, ind lab x i * ‖Left i‖ ^ 2) := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    have eA : (∑ j ∈ F with lab j = x, ‖L j‖ ^ 2) = A := sum_filter_eq_ind lab x F _
    have eB : (∑ j ∈ F with lab j = x, ‖Left j‖ ^ 2) = ∑ j ∈ F, ind lab x j * ‖Left j‖ ^ 2 :=
      sum_filter_eq_ind lab x F _
    rw [eA, eB]
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    exact hsL.sum_le_tsum F (fun i _ => mul_nonneg (ind_nonneg _ _ _) (sq_nonneg _))
  calc ∑ j ∈ F with lab j = x, ‖φ j‖ * ‖L j‖ * ‖Left j‖
      ≤ Φ x * (Real.sqrt A * (C * ∑ n ∈ S, c n *
          Real.sqrt (∑' i, ind lab x i * ‖P n i‖ ^ 2))) := by
        refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans ?_) hx.le)
        exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)
    _ = C * ∑ n ∈ S, c n * (Φ x * Real.sqrt A *
          Real.sqrt (∑' i, ind lab x i * ‖P n i‖ ^ 2)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n hn => ?_) hC
        refine mul_le_mul_of_nonneg_left ?_ (hc n)
        have := hΦ n hn
        calc Φ x * Real.sqrt A * Real.sqrt (∑' i, ind lab x i * ‖P n i‖ ^ 2)
            ≤ (U n x * V n x) * Real.sqrt A *
                Real.sqrt (∑' i, ind lab x i * ‖P n i‖ ^ 2) := by gcongr
          _ = _ := by ring

lemma sum_ind_le_one {J Λ : Type} (lab : J → Λ) (K : Finset Λ) (i : J) :
    ∑ x ∈ K, ind lab x i ≤ 1 := by
  classical
  have : ∑ x ∈ K, ind lab x i = ∑ x ∈ K, if lab i = x then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_; unfold ind; rfl
  rw [this, Finset.sum_ite_eq]
  split_ifs <;> norm_num

/-- `∑_{x∈K} V(x)² ∑'_i 1_{lab i = x} |P_i|² ≤ ∑'_i V(lab i)² |P_i|²`. -/
lemma sum_fiber_tsum_le {J Λ : Type} (lab : J → Λ) (K : Finset Λ) (V : Λ → ℝ) (P : J → ℂ)
    (hs : Summable (fun i => V (lab i) ^ 2 * ‖P i‖ ^ 2)) :
    ∑ x ∈ K, V x ^ 2 * ∑' i, ind lab x i * ‖P i‖ ^ 2 ≤
      ∑' i, V (lab i) ^ 2 * ‖P i‖ ^ 2 := by
  classical
  have e : ∀ x, V x ^ 2 * ∑' i, ind lab x i * ‖P i‖ ^ 2 =
      ∑' i, ind lab x i * (V (lab i) ^ 2 * ‖P i‖ ^ 2) := by
    intro x
    rw [← tsum_mul_left]
    congr 1; funext i
    unfold ind; split_ifs with h
    · rw [h]; ring
    · ring
  have hsx : ∀ x ∈ K, Summable (fun i => ind lab x i * (V (lab i) ^ 2 * ‖P i‖ ^ 2)) :=
    fun x _ => Summable.of_nonneg_of_le
      (fun i => mul_nonneg (ind_nonneg _ _ _) (by positivity))
      (fun i => by
        have := ind_le_one lab x i
        have h0 : 0 ≤ V (lab i) ^ 2 * ‖P i‖ ^ 2 := by positivity
        nlinarith) hs
  simp_rw [e]
  rw [← Summable.tsum_finsetSum hsx]
  refine Summable.tsum_le_tsum (fun i => ?_) (summable_sum hsx) hs
  rw [← Finset.sum_mul]
  have h0 : 0 ≤ V (lab i) ^ 2 * ‖P i‖ ^ 2 := by positivity
  have := sum_ind_le_one lab K i
  nlinarith

/-- **ABL per fiber + Cauchy–Schwarz over the spectrum** (abstract form of Lichtman's
treatment of `M_reg`, `M_exc`, `H`, `E` in the proof of Theorem 10.2). -/
theorem abl_cs {J Λ : Type} (lab : J → Λ) (S : Finset ℕ) (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n)
    (C : ℝ) (hC : 0 ≤ C) (Left : J → ℂ) (P : ℕ → J → ℂ) (L φ : J → ℂ) (Φ : Λ → ℝ)
    (U V : ℕ → Λ → ℝ) (hU : ∀ n y, 0 ≤ U n y) (hV : ∀ n y, 0 ≤ V n y)
    (hφ : ∀ j, ‖φ j‖ ≤ Φ (lab j)) (hΦ : ∀ n ∈ S, ∀ x, Φ x ≤ U n x * V n x)
    (hsum : ∀ n ∈ S, Summable (fun i => V n (lab i) ^ 2 * ‖P n i‖ ^ 2))
    (hABL : ∀ x, (∀ n ∈ S, Summable (fun i => ind lab x i * ‖P n i‖ ^ 2)) →
      Summable (fun i => ind lab x i * ‖Left i‖ ^ 2) ∧
      Real.sqrt (∑' i, ind lab x i * ‖Left i‖ ^ 2) ≤
        C * ∑ n ∈ S, c n * Real.sqrt (∑' i, ind lab x i * ‖P n i‖ ^ 2))
    (F : Finset J) :
    ∑ j ∈ F, ‖φ j‖ * ‖L j‖ * ‖Left j‖ ≤
      C * ∑ n ∈ S, c n * (Real.sqrt (∑ j ∈ F, U n (lab j) ^ 2 * ‖L j‖ ^ 2) *
        Real.sqrt (∑' i, V n (lab i) ^ 2 * ‖P n i‖ ^ 2)) := by
  classical
  set K := F.image lab
  set A : Λ → ℝ := fun x => ∑ j ∈ F, ind lab x j * ‖L j‖ ^ 2
  set B : ℕ → Λ → ℝ := fun n x => ∑' i, ind lab x i * ‖P n i‖ ^ 2
  have hA0 : ∀ x, 0 ≤ A x := fun x =>
    Finset.sum_nonneg fun j _ => mul_nonneg (ind_nonneg _ _ _) (sq_nonneg _)
  have hB0 : ∀ n x, 0 ≤ B n x := fun n x =>
    tsum_nonneg fun i => mul_nonneg (ind_nonneg _ _ _) (sq_nonneg _)
  rw [← Finset.sum_fiberwise_of_maps_to (t := K) (g := lab)
    (fun j hj => Finset.mem_image_of_mem lab hj)]
  have hfib : ∀ x ∈ K, ∑ j ∈ F with lab j = x, ‖φ j‖ * ‖L j‖ * ‖Left j‖ ≤
      C * ∑ n ∈ S, c n * ((U n x * Real.sqrt (A x)) * (V n x * Real.sqrt (B n x))) := by
    intro x _
    rcases lt_or_ge 0 (Φ x) with hx | hx
    · exact fiber_bound lab S c hc C hC Left P L φ Φ U V hU hV hφ x hx
        (fun n hn => hΦ n hn x) hsum (hABL x) F
    · refine le_trans ?_ (mul_nonneg hC (Finset.sum_nonneg fun n _ =>
        mul_nonneg (hc n) (by have := hU n x; have := hV n x; positivity)))
      refine Finset.sum_nonpos fun j hj => ?_
      have hj' := (Finset.mem_filter.mp hj).2
      have h1 := hφ j; rw [hj'] at h1
      have : ‖φ j‖ = 0 := le_antisymm (h1.trans hx) (norm_nonneg _)
      rw [this]; simp
  refine (Finset.sum_le_sum hfib).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hC
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (hc n)
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  gcongr
  · -- ∑_x (U √A)² = ∑_j U(lab j)² ‖L j‖²
    apply le_of_eq
    have : ∀ x ∈ K, (U n x * Real.sqrt (A x)) ^ 2 =
        ∑ j ∈ F with lab j = x, U n (lab j) ^ 2 * ‖L j‖ ^ 2 := by
      intro x _
      rw [mul_pow, Real.sq_sqrt (hA0 x), sum_filter_eq_ind lab x F, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold ind; split_ifs with h
      · rw [h]; ring
      · ring
    rw [Finset.sum_congr rfl this,
      Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem lab hj)]
  · have : ∀ x ∈ K, (V n x * Real.sqrt (B n x)) ^ 2 = V n x ^ 2 * B n x := by
      intro x _; rw [mul_pow, Real.sq_sqrt (hB0 n x)]
    rw [Finset.sum_congr rfl this]
    exact sum_fiber_tsum_le lab K (V n) (P n) (hsum n hn)

end Thm102S

end Goldbach1745928.V7.Spectral
