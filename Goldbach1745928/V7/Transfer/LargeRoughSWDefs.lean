import Goldbach1745928.V7.Transfer.LargeRoughSWIdent
import Goldbach1745928.V7.Transfer.LargeRoughSWCount

/-!
# `lem:rough-sw` helpers: the real-valued rough sequence and its discrepancy

`rseq z lo hi a n = 1_{lo≤n<hi} 1_{P⁻(n)>z} a(n)` (real), and `rdisc` is the (aux-sw)
discrepancy. On `n ∼ U` with `(n,d)=1`, roughness is coprimality to `D = d · P(z)`, and the
discrepancy becomes `pdisc` of `1_{(n,D)=1} a(n)` on one interval `(L, R]`.
-/

open Finset

namespace Goldbach1745928.V7.Transfer.RoughSW

open Goldbach1745928.V7.Lichtman

/-- `1_{[lo,hi)}(n) 1_{P⁻(n) > z} a(n)`, real-valued. -/
noncomputable def rseq (z : ℝ) (lo hi : ℕ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  open Classical in
  if lo ≤ n ∧ n < hi ∧ AllPrimeFactorsGt z n then a n else 0

/-- The (aux-sw) discrepancy of a real sequence. -/
noncomputable def rdisc (α : ℕ → ℝ) (U : ℝ) (d q c : ℕ) : ℝ :=
  (∑ n ∈ dyadic U with (n ≡ c [MOD q] ∧ n.Coprime d), α n) -
    (1 / (q.totient : ℝ)) * ∑ n ∈ dyadic U with n.Coprime (d * q), α n

theorem sw_of_rdisc {α : ℕ → ℝ} {U : ℝ} {B : ℕ} {K : ℝ → ℝ}
    (h : ∀ A : ℝ, 1 < A → ∀ d q c : ℕ, 1 ≤ d → 1 ≤ q → c.Coprime q →
      |rdisc α U d q c| ≤ K A * U * (d.divisors.card : ℝ) ^ B / Real.log U ^ A) :
    SiegelWalfiszAt (fun n => ((α n : ℝ) : ℂ)) U B K := by
  intro A hA d q c hd hq hc
  have e : (∑ n ∈ dyadic U with (n ≡ c [MOD q] ∧ n.Coprime d), ((α n : ℝ) : ℂ)) -
      (1 / (q.totient : ℂ)) * ∑ n ∈ dyadic U with n.Coprime (d * q), ((α n : ℝ) : ℂ) =
      ((rdisc α U d q c : ℝ) : ℂ) := by
    unfold rdisc; push_cast; rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact h A hA d q c hd hq hc

/-- Rewriting a filtered sum of `rseq` over `n ∼ U` as a sum over `(L, R]`. -/
theorem sum_rseq_eq {z U : ℝ} (lo hi : ℕ) (a : ℕ → ℝ) (D : ℕ)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ n, 1 ≤ n → (P n ∧ AllPrimeFactorsGt z n ↔ Q n ∧ n.Coprime D)) :
    ∑ n ∈ dyadic U with P n, rseq z lo hi a n =
      ∑ n ∈ Ioc (max ⌊U⌋₊ (lo - 1)) (min ⌊2 * U⌋₊ (hi - 1)) with Q n,
        (if n.Coprime D then a n else 0) := by
  classical
  unfold dyadic
  rw [sum_filter, sum_filter]
  have hsub : Ioc (max ⌊U⌋₊ (lo - 1)) (min ⌊2 * U⌋₊ (hi - 1)) ⊆ Ioc ⌊U⌋₊ ⌊2 * U⌋₊ := by
    intro n hn; simp only [mem_Ioc] at hn ⊢; omega
  rw [← inter_eq_right.mpr hsub, ← sum_ite_mem]
  refine sum_congr rfl (fun n hn => ?_)
  rw [mem_Ioc] at hn
  have hn1 : 1 ≤ n := by omega
  have hmem : n ∈ Ioc (max ⌊U⌋₊ (lo - 1)) (min ⌊2 * U⌋₊ (hi - 1)) ↔ lo ≤ n ∧ n < hi := by
    rw [mem_Ioc]; omega
  have key := hPQ n hn1
  unfold rseq
  by_cases hI : lo ≤ n ∧ n < hi
  · rw [if_pos (hmem.mpr hI)]
    by_cases hP : P n <;> by_cases hr : AllPrimeFactorsGt z n <;> by_cases hQ : Q n <;>
      by_cases hc : n.Coprime D <;> simp_all
  · rw [if_neg (fun h => hI (hmem.mp h))]
    simp_all

/-- The (aux-sw) discrepancy of `rseq` is a plain discrepancy on `(L, R]` of
`1_{(n, d P(z)) = 1} a(n)`. -/
theorem rdisc_rseq_eq {z : ℝ} (hz : 0 ≤ z) (U : ℝ) (lo hi : ℕ) (a : ℕ → ℝ) (d q c : ℕ) :
    rdisc (rseq z lo hi a) U d q c =
      pdisc (fun n => if n.Coprime (d * primorial ⌊z⌋₊) then a n else 0) q c
        (max ⌊U⌋₊ (lo - 1)) (min ⌊2 * U⌋₊ (hi - 1)) := by
  unfold rdisc pdisc
  rw [sum_rseq_eq lo hi a (d * primorial ⌊z⌋₊) (fun n => n ≡ c [MOD q] ∧ n.Coprime d)
      (fun n => n ≡ c [MOD q]) (fun n _ => ?_),
    sum_rseq_eq lo hi a (d * primorial ⌊z⌋₊) (fun n => n.Coprime (d * q))
      (fun n => n.Coprime q) (fun n _ => ?_)]
  · rw [rough_iff_coprime_primorial hz]
    simp only [Nat.coprime_mul_iff_right]
    tauto
  · rw [rough_iff_coprime_primorial hz]
    simp only [Nat.coprime_mul_iff_right]
    tauto

end Goldbach1745928.V7.Transfer.RoughSW
