import Goldbach1745928.V7.Transfer.DistPieceDefs
import Goldbach1745928.V7.Transfer.DistBilinear
import Goldbach1745928.RoughConvolution

/-!
# V7 §3.7–§3.9: definitions for boxes without a small slot

* `wErr N Q c f = ∑_{d ≤ Q} c(d) ∑_{n < N} f(n) (1_{n ≡ N (d)} - 1_{(n,d)=1}/φ(d))`, the signed
  modulus error of a product weight `f` (an arithmetic function); linear in `f`.
* `slotAF lo hi` (primes in `[lo,hi)`), `thetaAF lo hi` (the same weighted by `log p`),
  `lamAF z lo hi` (`Λ` on `z`-rough integers of `[lo,hi)`), `boxAF b = ∏ᵢ slotAF`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction

/-- The signed modulus error of a product weight. -/
noncomputable def wErr (N Q : ℕ) (c : ℕ → ℝ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ d ∈ Icc 1 Q, c d * ∑ n ∈ range N, f n * kern N d n

theorem wErr_add (N Q : ℕ) (c : ℕ → ℝ) (f g : ArithmeticFunction ℝ) :
    wErr N Q c (f + g) = wErr N Q c f + wErr N Q c g := by
  unfold wErr
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ArithmeticFunction.add_apply, add_mul]

theorem wErr_sub (N Q : ℕ) (c : ℕ → ℝ) (f g : ArithmeticFunction ℝ) :
    wErr N Q c (f - g) = wErr N Q c f - wErr N Q c g := by
  have h := wErr_add N Q c (f - g) g
  rw [sub_add_cancel] at h
  linarith

theorem wErr_sum {ι : Type*} (s : Finset ι) (N Q : ℕ) (c : ℕ → ℝ)
    (f : ι → ArithmeticFunction ℝ) :
    wErr N Q c (∑ i ∈ s, f i) = ∑ i ∈ s, wErr N Q c (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [wErr]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, wErr_add, ih]

/-- Restriction of an arithmetic function to `[lo, hi)`. -/
noncomputable def cutAF (lo hi : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if lo ≤ n ∧ n < hi then f n else 0, by simp⟩

theorem cutAF_apply (lo hi : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    cutAF lo hi f n = if lo ≤ n ∧ n < hi then f n else 0 := rfl

/-- The indicator of the primes of `[lo, hi)`. -/
noncomputable def slotAF (lo hi : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if lo ≤ n ∧ n < hi ∧ n.Prime then 1 else 0, by simp [Nat.not_prime_zero]⟩

theorem slotAF_apply (lo hi n : ℕ) :
    slotAF lo hi n = if lo ≤ n ∧ n < hi ∧ n.Prime then 1 else 0 := rfl

/-- The primes of `[lo, hi)` weighted by `log p`. -/
noncomputable def thetaAF (lo hi : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if lo ≤ n ∧ n < hi ∧ n.Prime then Real.log n else 0, by simp [Nat.not_prime_zero]⟩

theorem thetaAF_apply (lo hi n : ℕ) :
    thetaAF lo hi n = if lo ≤ n ∧ n < hi ∧ n.Prime then Real.log n else 0 := rfl

/-- `Λ` on the `z`-rough integers of `[lo, hi)`. -/
noncomputable def lamAF (z : ℝ) (lo hi : ℕ) : ArithmeticFunction ℝ :=
  cutAF lo hi (HeathBrown.roughPart z (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ))

theorem lamAF_apply (z : ℝ) (lo hi n : ℕ) :
    lamAF z lo hi n =
      if lo ≤ n ∧ n < hi then (if HeathBrown.Rough z n then (ArithmeticFunction.vonMangoldt n : ℝ) else 0) else 0 := by
  unfold lamAF
  rw [cutAF_apply, HeathBrown.roughPart_apply]

/-- The box weight `∏ᵢ 1_{primes of slot i}` (Dirichlet product). -/
noncomputable def boxAF {k : ℕ} (b : Box k) : ArithmeticFunction ℝ :=
  ∏ i, slotAF (b.lo i) (b.hi i)

end Goldbach1745928.V7.Transfer
