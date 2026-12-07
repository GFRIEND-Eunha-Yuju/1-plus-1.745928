import Goldbach1745928.V7.Transfer.LargeCoreDefs

/-!
# V7 §3.8: `wErr` of a medium cell times `β` as a sum of dyadic pieces

`mpiece` is the contribution of `q₁ ∼ Q₁, q₂ ∼ Q₂, q₃ ∼ Q₃, m ∼ M` (`Qⱼ = 2^{rⱼ}/2`,
`M = 2^{r₄}/2`), with `a ∈ dy r` the cell variable.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-- Truncation of `β` to `0 < m < N`. -/
noncomputable def truncAF (N : ℕ) (β : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun m => if 0 < m ∧ m < N then β m else 0, by simp⟩

theorem truncAF_apply (N : ℕ) (β : ArithmeticFunction ℝ) (m : ℕ) :
    truncAF N β m = if 0 < m ∧ m < N then β m else 0 := rfl

theorem truncAF_ne_zero {N : ℕ} {β : ArithmeticFunction ℝ} {m : ℕ} (h : truncAF N β m ≠ 0) :
    β m ≠ 0 := by
  rw [truncAF_apply] at h
  split_ifs at h
  · exact h
  · exact absurd rfl h

theorem truncAF_abs_le {N : ℕ} {β : ArithmeticFunction ℝ} (hβ : ∀ m, |β m| ≤ 1) (m : ℕ) :
    |truncAF N β m| ≤ 1 := by
  rw [truncAF_apply]; split_ifs
  · exact hβ m
  · simp

/-- One dyadic piece of a medium cell. -/
noncomputable def mpiece (N r : ℕ) (α β A B C : ℕ → ℝ) (r₁ r₂ r₃ r₄ : ℕ) : ℝ :=
  ∑ q₁ ∈ dy r₁, ∑ q₂ ∈ dy r₂, ∑ q₃ ∈ dy r₃, ∑ m ∈ dy r₄,
    A q₁ * B q₂ * C q₃ * (β m * ∑ a ∈ dy r, α a * kern N (q₁ * q₂ * q₃) (a * m))

theorem mem_dy_bounds {r a : ℕ} (h : a ∈ dy r) : 1 ≤ a ∧ a ≤ 2 ^ r := by
  rw [dy_eq, Finset.mem_Ioc] at h; omega

theorem inner_expand {N L r : ℕ} (α β : ArithmeticFunction ℝ) (hNL : N ≤ 2 ^ L)
    (hα : ∀ a, α a ≠ 0 → a ∈ dy r) (hlt : ∀ a m, α a ≠ 0 → β m ≠ 0 → a * m < N) (d : ℕ) :
    ∑ n ∈ range N, (α * β) n * kern N d n =
      ∑ m ∈ Ioc 0 (2 ^ L), truncAF N β m * ∑ a ∈ dy r, α a * kern N d (a * m) := by
  set βt := truncAF N β
  set T : Finset ℕ := Ioc 0 (2 ^ L)
  set R := 2 ^ r * 2 ^ L
  set F : ℕ → ℝ := fun n => if n < N then kern N d n else 0
  have ha : ∀ n ∈ range N, (α * β) n = (α * βt) n := by
    intro n hn
    rw [Finset.mem_range] at hn
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨hx1, hn0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have h2 : x.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) ⟨x.1, by rw [← hx1, mul_comm]⟩
    have h0 : 0 < x.2 := Nat.pos_of_ne_zero fun h => hn0 (by rw [← hx1, h, mul_zero])
    simp only [βt, truncAF_apply, if_pos (And.intro h0 (lt_of_le_of_lt h2 hn))]
  have hT : ∀ y, βt y ≠ 0 → y ∈ T := by
    intro y hy
    rw [truncAF_apply] at hy
    split_ifs at hy with h
    · exact Finset.mem_Ioc.mpr ⟨h.1, (h.2.le.trans hNL)⟩
    · exact absurd rfl hy
  have hR : ∀ x ∈ dy r, ∀ y ∈ T, 1 ≤ x * y ∧ x * y ≤ R := by
    intro x hx y hy
    obtain ⟨x1, x2⟩ := mem_dy_bounds hx
    obtain ⟨y1, y2⟩ := Finset.mem_Ioc.mp hy
    exact ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), Nat.mul_le_mul x2 y2⟩
  have hb := sum_mul_apply α βt hα hT hR F
  have hNR : N ≤ R := hNL.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : ∑ n ∈ range N, (α * β) n * kern N d n = ∑ n ∈ Icc 1 R, (α * βt) n * F n := by
    rw [Finset.sum_congr rfl fun n hn => by rw [ha n hn]]
    have e1 : ∑ n ∈ Icc 1 R, (α * βt) n * F n = ∑ n ∈ Ico 1 N, (α * βt) n * kern N d n := by
      simp only [F, mul_ite, mul_zero]
      rw [← Finset.sum_filter]
      congr 1
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [e1]
    symm
    refine Finset.sum_subset (fun n hn => ?_) (fun n hn hn' => ?_)
    · rw [Finset.mem_Ico] at hn; exact Finset.mem_range.mpr hn.2
    · have : n = 0 := by
        rw [Finset.mem_range] at hn; rw [Finset.mem_Ico] at hn'; omega
      subst this; simp
  rw [hc, hb, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h1 : α x = 0
  · simp [h1]
  by_cases h2 : βt y = 0
  · simp [h2]
  have : x * y < N := hlt x y h1 (truncAF_ne_zero h2)
  simp only [F, if_pos this]
  ring
theorem wErr_cell_expand {N Q L r : ℕ} {c : ℕ → ℝ} {coef : ℝ}
    {A B C α β : ArithmeticFunction ℝ} (hc : ∀ d, c d = coef * (A * B * C) d)
    (hsupp : ∀ d, c d ≠ 0 → d ≤ Q) (hNL : N ≤ 2 ^ L) (hQ : Q ≤ (2 ^ L) ^ 3)
    (hA : ∀ q, A q ≠ 0 → 1 ≤ q ∧ q ≤ N) (hB : ∀ q, B q ≠ 0 → 1 ≤ q ∧ q ≤ N)
    (hC : ∀ q, C q ≠ 0 → 1 ≤ q ∧ q ≤ N)
    (hα : ∀ a, α a ≠ 0 → a ∈ dy r) (hlt : ∀ a m, α a ≠ 0 → β m ≠ 0 → a * m < N) :
    wErr N Q c (α * β) = coef * ∑ r₁ ∈ range (L + 1), ∑ r₂ ∈ range (L + 1),
      ∑ r₃ ∈ range (L + 1), ∑ r₄ ∈ range (L + 1),
        mpiece N r α (truncAF N β) A B C r₁ r₂ r₃ r₄ := by
  set S : Finset ℕ := Ioc 0 (2 ^ L)
  have memS : ∀ q, 1 ≤ q → q ≤ N → q ∈ S := fun q h1 h2 =>
    Finset.mem_Ioc.mpr ⟨by omega, h2.trans hNL⟩
  set F : ℕ → ℝ := fun d => ∑ m ∈ S, truncAF N β m * ∑ a ∈ dy r, α a * kern N d (a * m)
  have h1 : wErr N Q c (α * β) = ∑ d ∈ Icc 1 Q, c d * F d := by
    unfold wErr
    exact Finset.sum_congr rfl fun d _ => by rw [inner_expand α β hNL hα hlt d]
  have h2 : ∑ d ∈ Icc 1 Q, c d * F d = ∑ d ∈ Icc 1 ((2 ^ L) ^ 3), c d * F d := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hQ) fun d hd hd' => ?_
    have : c d = 0 := by
      by_contra h
      exact hd' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd).1, hsupp d h⟩)
    rw [this, zero_mul]
  have hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ 2 ^ L := fun x hx => by
    have := Finset.mem_Ioc.mp hx; exact ⟨by omega, this.2⟩
  have h3 : ∑ d ∈ Icc 1 ((2 ^ L) ^ 3), c d * F d =
      coef * ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, A x * B y * C z * F (x * y * z) := by
    rw [← sum_mul3_apply A B C hS (fun x hx => memS x (hA x hx).1 (hA x hx).2)
      (fun x hx => memS x (hB x hx).1 (hB x hx).2) (fun x hx => memS x (hC x hx).1 (hC x hx).2)
      le_rfl F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hc]; ring
  rw [h1, h2, h3]
  congr 1
  have := sum4_dyadic L (fun x y z m =>
    A x * B y * C z * (truncAF N β m * ∑ a ∈ dy r, α a * kern N (x * y * z) (a * m)))
  simp only [mpiece]
  rw [← this]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]

end Goldbach1745928.V7.Transfer
