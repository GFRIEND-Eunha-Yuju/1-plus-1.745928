import Goldbach1745928.V7.Transfer.DistSmallPiece

/-!
# V7 §3.6: `trueDisc` of a small-slot box as a sum of dyadic pieces
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem rest_prod_pos {k : ℕ} {b : Box k} {i : Fin k} {p' : Fin k → ℕ} (hp' : p' ∈ b.rest i) :
    1 ≤ ∏ j, p' j := by
  simp only [Box.rest, Fintype.mem_piFinset] at hp'
  refine Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun j _ => ?_)
  have := hp' j
  split_ifs at this with hj
  · simp at this; omega
  · simp only [Box.slot, Finset.mem_filter] at this
    exact this.2.ne_zero

theorem trueDisc_expand {k N Q L : ℕ} (b : Box k) (i : Fin k)
    (hlt : ∀ p ∈ b.tuples, ∏ j, p j < N) {n₀ : ℕ} (hn₀ : n₀ ∈ b.slot i) {c : ℕ → ℝ}
    {coef : ℝ} {A B C : ArithmeticFunction ℝ} (hc : ∀ d, c d = coef * (A * B * C) d)
    (hsupp : ∀ d, c d ≠ 0 → d ≤ Q) (hNL : N ≤ 2 ^ L) (hQ : Q ≤ (2 ^ L) ^ 3)
    (hA : ∀ q, A q ≠ 0 → 1 ≤ q ∧ q ≤ N) (hB : ∀ q, B q ≠ 0 → 1 ≤ q ∧ q ≤ N)
    (hC : ∀ q, C q ≠ 0 → 1 ≤ q ∧ q ≤ N) :
    trueDisc N Q b c = coef * ∑ r₁ ∈ range (L + 1), ∑ r₂ ∈ range (L + 1),
      ∑ r₃ ∈ range (L + 1), ∑ r₄ ∈ range (L + 1), dpiece N b i A B C r₁ r₂ r₃ r₄ := by
  set S : Finset ℕ := Ioc 0 (2 ^ L)
  have memS : ∀ q, 1 ≤ q → q ≤ N → q ∈ S := fun q h1 h2 =>
    Finset.mem_Ioc.mpr ⟨by omega, h2.trans hNL⟩
  set F : ℕ → ℝ := fun d => ∑ n ∈ b.slot i, ∑ p' ∈ b.rest i, kern N d (n * ∏ j, p' j)
  have h1 : trueDisc N Q b c = ∑ d ∈ Icc 1 Q, c d * F d := by
    unfold trueDisc
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [boxTerm_eq b hlt d, Box.sum_split b i]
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
  have hrest : ∀ p' ∈ b.rest i, ∏ j, p' j ∈ S := by
    intro p' hp'
    have h1 := rest_prod_pos hp'
    obtain ⟨ht, htp⟩ := b.update_mem i hn₀ hp'
    have := hlt _ ht
    rw [htp] at this
    have hn1 : 1 ≤ n₀ := by
      simp only [Box.slot, Finset.mem_filter] at hn₀; exact hn₀.2.one_lt.le
    exact memS _ h1 (by nlinarith)
  have hF : ∀ d, F d = ∑ m ∈ S, restCnt b i m * ∑ n ∈ b.slot i, kern N d (n * m) := by
    intro d
    simp only [F]
    rw [Finset.sum_congr rfl fun n _ => sum_rest_eq b i hrest (fun m => kern N d (n * m)),
      Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  rw [h1, h2, h3]
  congr 1
  have := sum4_dyadic L (fun x y z m =>
    A x * B y * C z * (restCnt b i m * ∑ n ∈ b.slot i, kern N (x * y * z) (n * m)))
  simp only [dpiece]
  rw [← this]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    Finset.sum_congr rfl fun z _ => ?_
  rw [hF, Finset.mul_sum]

theorem abs_sum4_le {s : Finset ℕ} {f : ℕ → ℕ → ℕ → ℕ → ℝ} {β : ℝ}
    (h : ∀ a b c d, |f a b c d| ≤ β) :
    |∑ a ∈ s, ∑ b ∈ s, ∑ c ∈ s, ∑ d ∈ s, f a b c d| ≤ (s.card : ℝ) ^ 4 * β := by
  have step : ∀ (g : ℕ → ℝ) (γ : ℝ), (∀ a, |g a| ≤ γ) → |∑ a ∈ s, g a| ≤ s.card * γ :=
    fun g γ hg => (Finset.abs_sum_le_sum_abs _ _).trans (by
      simpa using Finset.sum_le_card_nsmul s _ γ fun a _ => hg a)
  calc _ ≤ s.card * (s.card * (s.card * (s.card * β))) :=
        step _ _ fun a => step _ _ fun b => step _ _ fun c => step _ _ fun d => h a b c d
    _ = _ := by ring

end Goldbach1745928.V7.Transfer
