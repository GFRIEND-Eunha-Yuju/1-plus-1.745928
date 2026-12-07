import Goldbach1745928.V7.Spectral.LargeSieveP3Off
import Goldbach1745928.V7.Spectral.LargeSieveP3Bump
import Goldbach1745928.V7.Spectral.LargeSieveP3Exp

/-!
# P3 leaf: the summation box and `Csum` as a `psi`-sum (spec1)

Box for `η_N`: `a = ⌊N/2⌋`, `b = ⌈5N/2⌉`, NSP domain `(a - A, b + A)`.
-/

open Finset

namespace Goldbach1745928.V7.Spectral.P3

open NSP

noncomputable def boxA (N : ℝ) : ℤ := ⌊N / 2⌋
noncomputable def boxB (N : ℝ) : ℤ := ⌈5 * N / 2⌉
noncomputable def boxR (N : ℝ) (A : ℕ) : Finset ℤ := Icc (boxA N) (boxB N + A)

structure BoxFacts (N : ℝ) (A : ℕ) : Prop where
  hab : boxA N ≤ boxB N
  hlo4 : N / 4 ≤ (boxA N : ℝ) - A
  hlo45 : 9 * N / 20 ≤ (boxA N : ℝ) - A
  hhi : (boxB N : ℝ) + A ≤ 4 * N - 1
  hla : ((boxA N : ℝ) - A) + A ≤ boxA N
  hbh : (boxB N : ℝ) + A ≤ (boxB N : ℝ) + A
  hlen : (boxB N : ℝ) + A - boxA N + 1 ≤ 3 * N
  hsupp : ∀ x, x ∉ Set.Ioo (boxA N : ℝ) (boxB N) → etaN N x = 0

theorem boxFacts {N : ℝ} {A : ℕ} (hN : 20 * (A + 2) ≤ N) : BoxFacts N A := by
  have hA : (0 : ℝ) ≤ A := A.cast_nonneg
  have hN0 : 0 < N := by linarith
  have ha1 : (boxA N : ℝ) ≤ N / 2 := Int.floor_le _
  have ha2 : N / 2 - 1 < (boxA N : ℝ) := by
    have := Int.lt_floor_add_one (N / 2); simp only [boxA]; linarith
  have hb1 : 5 * N / 2 ≤ (boxB N : ℝ) := Int.le_ceil _
  have hb2 : (boxB N : ℝ) < 5 * N / 2 + 1 := by
    have := Int.ceil_lt_add_one (5 * N / 2); simp only [boxB]; linarith
  refine ⟨?_, by linarith, by linarith, by linarith, by linarith, le_rfl, by linarith, ?_⟩
  · have : (boxA N : ℝ) ≤ boxB N := by linarith
    exact_mod_cast this
  · intro x hx
    have hx' : x ∉ Set.Ioo (N / 2) (5 * N / 2) := fun h =>
      hx ⟨by linarith [h.1], by linarith [h.2]⟩
    simp only [etaN, etaR_zero (x := x) hN0 hx', Complex.ofReal_zero]

lemma csum_eq_psi (c : ℕ) (R : Finset ℤ) (N : ℝ) (k : ℤ) (β : ℝ) :
    Csum c R (fun n => etaR N n) k β =
      ∑ m ∈ R, etaN N m * ePhase (psi ((k : ℝ) / c) β) m := by
  unfold Csum
  refine sum_congr rfl fun m _ => ?_
  simp only [etaN, ePhase, psi, eAdd]
  congr 2; push_cast; ring

end Goldbach1745928.V7.Spectral.P3
