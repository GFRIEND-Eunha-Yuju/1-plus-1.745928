import Goldbach1745928.V7.Transfer.LargeMobSW
import Goldbach1745928.V7.Lichtman.Prop52Statement
import Goldbach1745928.V7.Transfer.LargeRoughSWOne
import Goldbach1745928.V7.Transfer.LargeRoughSWMobCase
import Goldbach1745928.V7.Transfer.LargeRoughSWLog

/-!
# V7 `lem:rough-sw`: rough medium slots satisfy Lichtman's (aux-sw)

For `x^{3δ} ≤ U ≤ x`, an interval `[lo, hi)` and `a ∈ {1, μ, log n / log(2U)}`, the sequence
`1_{[lo,hi)}(n) 1_{P⁻(n) > z₀(x)} a(n)` satisfies `SiegelWalfiszAt · U B K` with `B, K`
depending only on `δ`. Proof (V7): Brun's upper polynomial for the roughness condition
(`H = 2⌊(log log x)²⌋`), the restricted Möbius identity
`μ(v)1_{(v,D')=1} = ∑_{ab=v} μ(a) 1_{b | D'^∞}`, `mobius_sw`, partial summation for `log`.
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.V7.Lichtman

/-- The coefficient types of a Heath-Brown slot. -/
inductive SlotKind
  | one
  | mob
  | log
  deriving DecidableEq

/-- The coefficient of a slot of kind `s` at scale `U` (the `log` kind normalized by `log(2U)`). -/
noncomputable def SlotKind.fn (U : ℝ) : SlotKind → ℕ → ℝ
  | .one => fun _ => 1
  | .mob => fun n => (μ n : ℝ)
  | .log => fun n => Real.log n / Real.log (2 * U)

/-- `1_{[lo,hi)}(n) 1_{P⁻(n) > z}(n) a(n)`. -/
noncomputable def roughSeq (z : ℝ) (lo hi : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℂ :=
  open Classical in
  if lo ≤ n ∧ n < hi ∧ AllPrimeFactorsGt z n then ((a n : ℝ) : ℂ) else 0

/-- **Rough medium slots** (V7 `lem:rough-sw`). -/
theorem roughSeq_SW {δ : ℝ} (hδ : 0 < δ) :
    ∃ (B : ℕ) (K : ℝ → ℝ) (X₀ : ℝ), ∀ x : ℝ, X₀ ≤ x → ∀ U : ℝ, x ^ (3 * δ) ≤ U → U ≤ x →
      ∀ (lo hi : ℕ) (s : SlotKind), SiegelWalfiszAt (roughSeq (z0 x) lo hi (s.fn U)) U B K := by
  obtain ⟨K1, X1, h1⟩ := RoughSW.rough_one_sw hδ
  obtain ⟨K2, X2, h2⟩ := RoughSW.rough_mob_sw hδ
  obtain ⟨X3, h3⟩ := RoughSW.x_facts hδ
  refine ⟨3, fun A => max (K1 A) (K2 A), max (max X1 X2) X3,
    fun x hx U hxU hUx lo hi s => ?_⟩
  have hx1 : X1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2 : X2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3 : X3 ≤ x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, hU0, hU1, -⟩ := h3 x hx3 U hxU hUx
  have hmono : ∀ (A k : ℝ) (d : ℕ), k ≤ max (K1 A) (K2 A) →
      k * U * (d.divisors.card : ℝ) ^ 3 / Real.log U ^ A ≤
        max (K1 A) (K2 A) * U * (d.divisors.card : ℝ) ^ 3 / Real.log U ^ A := by
    intro A k d hk
    have : 0 < Real.log U ^ A := Real.rpow_pos_of_pos (by linarith) _
    gcongr
  have hseq : ∀ a : ℕ → ℝ, roughSeq (z0 x) lo hi a =
      fun n => ((RoughSW.rseq (z0 x) lo hi a n : ℝ) : ℂ) := by
    intro a; funext n
    unfold roughSeq RoughSW.rseq
    split_ifs <;> simp
  cases s with
  | one =>
    show SiegelWalfiszAt (roughSeq (z0 x) lo hi (fun _ => 1)) U 3 _
    rw [hseq]
    refine RoughSW.sw_of_rdisc (fun A hA d q c hd hq hc => ?_)
    exact (h1 x hx1 U hxU hUx lo hi A hA d q c hd hq hc).trans
      (hmono A _ d (le_max_left _ _))
  | mob =>
    show SiegelWalfiszAt (roughSeq (z0 x) lo hi (fun n => (μ n : ℝ))) U 3 _
    rw [hseq]
    refine RoughSW.sw_of_rdisc (fun A hA d q c hd hq hc => ?_)
    exact (h2 x hx2 U hxU hUx lo hi A hA d q c hd hq hc).trans
      (hmono A _ d (le_max_right _ _))
  | log =>
    show SiegelWalfiszAt (roughSeq (z0 x) lo hi
      (fun n => Real.log n / Real.log (2 * U))) U 3 _
    rw [hseq]
    refine RoughSW.sw_of_rdisc (fun A hA d q c hd hq hc => ?_)
    have hU2 : 1 / 2 < U := by
      have := Real.add_one_le_exp (Real.log U)
      rw [Real.exp_log hU0] at this; linarith
    exact RoughSW.log_case hU2 lo hi d q c (fun lo' =>
      (h1 x hx1 U hxU hUx lo' hi A hA d q c hd hq hc).trans
        (hmono A _ d (le_max_left _ _)))

end Goldbach1745928.V7.Transfer
