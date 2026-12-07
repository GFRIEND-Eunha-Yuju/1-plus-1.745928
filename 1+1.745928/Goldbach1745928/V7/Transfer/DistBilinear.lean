import Goldbach1745928.V7.Transfer.DistPieceDefs

/-!
# V7 §3.6: a box as a bilinear form in one slot

`∑_{p ∈ 𝓑} f(∏p) = ∑_{n ∈ slot i} ∑_{p' ∈ rest} f(n ∏p')`, and the per-modulus term of
`trueDisc` is `∑_{p ∈ 𝓑} κ_d(∏p)` with Lichtman's kernel
`κ_d(x) = 1_{x ≡ N (d)} - 1_{(x,d)=1}/φ(d)`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-- The primes of slot `i`. -/
noncomputable def Box.slot {k : ℕ} (b : Box k) (i : Fin k) : Finset ℕ :=
  (Ico (b.lo i) (b.hi i)).filter Nat.Prime

/-- The tuples of the other slots (slot `i` frozen to `1`). -/
noncomputable def Box.rest {k : ℕ} (b : Box k) (i : Fin k) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun j => if j = i then {1} else b.slot j

theorem Box.sum_split {k : ℕ} (b : Box k) (i : Fin k) {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) :
    ∑ p ∈ b.tuples, f (∏ j, p j) = ∑ n ∈ b.slot i, ∑ p' ∈ b.rest i, f (n * ∏ j, p' j) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => (p i, Function.update p i 1))
    (fun x => Function.update x.2 i x.1) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Box.tuples, Fintype.mem_piFinset] at hp
    simp only [Finset.mem_product, Box.rest, Fintype.mem_piFinset]
    refine ⟨hp i, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; simp
    · simp only [hj, if_false, Function.update_of_ne hj]; exact hp j
  · intro x hx
    simp only [Finset.mem_product, Box.rest, Fintype.mem_piFinset] at hx
    simp only [Box.tuples, Fintype.mem_piFinset]
    intro j
    by_cases hj : j = i
    · subst hj; simpa [Box.slot] using hx.1
    · have := hx.2 j
      simp only [hj, if_false] at this
      simpa [Function.update_of_ne hj, Box.slot] using this
  · intro p _; simp
  · intro x hx
    simp only [Finset.mem_product, Box.rest, Fintype.mem_piFinset] at hx
    have h1 : x.2 i = 1 := by simpa using hx.2 i
    ext1
    · simp
    · simp only [Function.update_idem]
      rw [← h1, Function.update_eq_self]
  · intro p _
    congr 1
    rw [Finset.prod_update_of_mem (Finset.mem_univ i), one_mul, Finset.sdiff_singleton_eq_erase,
      Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

/-- Lichtman's kernel `1_{x ≡ N (d)} - 1_{(x,d)=1}/φ(d)`. -/
noncomputable def kern (N d x : ℕ) : ℝ :=
  (if ((x : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD (d : ℤ)] then 1 else 0) -
    (if x.Coprime d then 1 else 0) / (d.totient : ℝ)

theorem boxTerm_eq {k : ℕ} {N : ℕ} (b : Box k) (hlt : ∀ p ∈ b.tuples, ∏ j, p j < N) (d : ℕ) :
    boxCount N b d - boxCop b d / (d.totient : ℝ) = ∑ p ∈ b.tuples, kern N d (∏ j, p j) := by
  unfold boxCount boxCop kern
  rw [Finset.sum_sub_distrib,
    ← Finset.sum_div b.tuples (fun p => if (∏ j, p j).Coprime d then (1 : ℝ) else 0)]
  have e2 : (((b.tuples.filter fun p => (∏ j, p j).Coprime d).card : ℕ) : ℝ) =
      ∑ p ∈ b.tuples, (if (∏ j, p j).Coprime d then (1 : ℝ) else 0) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  rw [e2]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hle := (hlt p hp).le
  have : d ∣ N - ∏ j, p j ↔ ((∏ j, p j : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD (d : ℤ)] := by
    rw [← Nat.modEq_iff_dvd' hle, Int.natCast_modEq_iff]
  by_cases h : d ∣ N - ∏ j, p j
  · rw [if_pos h, if_pos (this.mp h)]; simp
  · rw [if_neg h, if_neg (fun h' => h (this.mpr h'))]; simp

end Goldbach1745928.V7.Transfer
