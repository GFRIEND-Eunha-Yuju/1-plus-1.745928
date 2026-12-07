import Goldbach1745928.V7.Transfer.DistPieceDefs
import MathlibNt.SieveTheory.LinearSieve.FiniteWeights

/-!
# Fundamental-lemma certificate, pointwise layer

For a lower-Möbius weight `λ` supported on divisors of `P` and a piece with unit
coefficient whose cell primes do not divide `P`:
`∑_{d ∣ n} (γ * λ)(d) ≤ 1[(n,P)=1] · #{ℓ ∈ cells : ∏ℓ ∣ n}` (`divSum_piece_le`).
-/

open Finset ArithmeticFunction
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-- A function on `ℕ` as an arithmetic function (value `0` at `0`). -/
noncomputable def toArith (f : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else f n, by simp⟩

theorem toArith_apply {f : ℕ → ℝ} {n : ℕ} (hn : n ≠ 0) : toArith f n = f n := by
  simp [toArith, hn]

theorem toArith_mul_apply (f g : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    (toArith f * toArith g) n = ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 := by
  rw [mul_apply]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ≠ 0 := fun h0 => hn (by rw [← h.1, h0, zero_mul])
  have h2 : x.2 ≠ 0 := fun h0 => hn (by rw [← h.1, h0, mul_zero])
  rw [toArith_apply h1, toArith_apply h2]

theorem divSum_eq_zeta (f : ℕ → ℝ) (n : ℕ) :
    divSum f n = (toArith f * (ArithmeticFunction.zeta : ArithmeticFunction ℕ)) n := by
  rw [coe_mul_zeta_apply, divSum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [toArith_apply (Nat.pos_of_mem_divisors hd).ne']

/-- `∑_{e ∣ m} λ(e) ≤ 1[(m,P)=1]` for a lower-Möbius weight supported on `P.divisors`. -/
theorem lowerMoebius_divSum_le {P : ℕ} {lam : ℕ → ℝ}
    (hcert : MathlibNt.SieveTheory.LinearSieve.IsLowerMoebiusOn P lam) (hsupp : ∀ e, lam e ≠ 0 → e ∣ P)
    {m : ℕ} (hm : m ≠ 0) : divSum lam m ≤ if m.Coprime P then 1 else 0 := by
  have hsplit : divSum lam m = ∑ e ∈ (m.gcd P).divisors, lam e := by
    rw [divSum]
    have hsub : (m.gcd P).divisors ⊆ m.divisors :=
      Nat.divisors_subset_of_dvd hm (Nat.gcd_dvd_left m P)
    refine (Finset.sum_subset hsub fun e he hne => ?_).symm
    by_contra hl
    have heP := hsupp e hl
    have hem := Nat.dvd_of_mem_divisors he
    exact hne (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd hem heP,
      (Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hm)).ne'⟩)
  rw [hsplit]
  exact hcert _ (Nat.gcd_dvd_right m P)

/-- `∑_{q ∣ n} γ(q) = #{ℓ : ∏ℓ ∣ n}`. -/
theorem sum_cellCount_divisors (N : ℕ) (cs : List Cell) {n : ℕ} (hn : n ≠ 0) :
    ∑ q ∈ n.divisors, cellCount N cs q =
      (((cellTuples N cs).filter fun ℓ => (∏ v, ℓ v) ∣ n).card : ℝ) := by
  have hfib := Finset.card_eq_sum_card_fiberwise
    (s := (cellTuples N cs).filter fun ℓ => (∏ v, ℓ v) ∣ n) (f := fun ℓ => ∏ v, ℓ v)
    (t := n.divisors) (fun ℓ hℓ => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hℓ).2, hn⟩)
  rw [hfib]
  push_cast
  refine Finset.sum_congr rfl fun q hq => ?_
  unfold cellCount
  congr 2
  ext ℓ
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ Nat.dvd_of_mem_divisors hq⟩, h2⟩
  · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩

/-- **Pointwise FL bound for one piece**: with unit coefficient, a lower-Möbius small
weight supported on `P.divisors`, and cell products coprime to `P`,
`∑_{d ∣ n} (γ * λ)(d) ≤ 1[(n,P)=1] · #{ℓ : ∏ℓ ∣ n}`. -/
theorem divSum_piece_le {N P : ℕ} {Pc : Piece} (hcoef : Pc.coef = 1)
    (hcert : MathlibNt.SieveTheory.LinearSieve.IsLowerMoebiusOn P Pc.small)
    (hsupp : ∀ e, Pc.small e ≠ 0 → e ∣ P)
    (hcop : ∀ q, cellCount N Pc.cells q ≠ 0 → q.Coprime P) {n : ℕ} (hn : n ≠ 0) :
    divSum (Pc.coeff N) n ≤ (if n.Coprime P then 1 else 0) *
      (((cellTuples N Pc.cells).filter fun ℓ => (∏ v, ℓ v) ∣ n).card : ℝ) := by
  set A := toArith (cellCount N Pc.cells)
  set B := toArith Pc.small
  have hc : ∀ d, d ≠ 0 → Pc.coeff N d = (A * B) d := by
    intro d hd
    rw [toArith_mul_apply _ _ hd, Piece.coeff, hcoef, one_mul]
  have h1 : divSum (Pc.coeff N) n = divSum (fun d => (A * B) d) n := by
    unfold divSum
    exact Finset.sum_congr rfl fun d hd => hc d (Nat.pos_of_mem_divisors hd).ne'
  have h2 : toArith (fun d => (A * B) d) = A * B := by
    ext d; by_cases hd : d = 0
    · simp [hd]
    · rw [toArith_apply hd]
  rw [h1, divSum_eq_zeta, h2, mul_assoc, mul_apply, ← sum_cellCount_divisors N _ hn,
    Finset.mul_sum, ← Nat.sum_divisorsAntidiagonal (f := fun q _ => _)]
  refine Finset.sum_le_sum fun x hx => ?_
  have hx' := Nat.mem_divisorsAntidiagonal.mp hx
  have hx1 : x.1 ≠ 0 := fun h0 => hn (by rw [← hx'.1, h0, zero_mul])
  have hx2 : x.2 ≠ 0 := fun h0 => hn (by rw [← hx'.1, h0, mul_zero])
  rw [toArith_apply hx1, ← divSum_eq_zeta]
  by_cases hq : cellCount N Pc.cells x.1 = 0
  · simp [hq]
  have hqP := hcop _ hq
  have hb := lowerMoebius_divSum_le hcert hsupp hx2
  have hiff : x.2.Coprime P ↔ n.Coprime P := by
    rw [← hx'.1, Nat.coprime_mul_iff_left]; exact ⟨fun h => ⟨hqP, h⟩, fun h => h.2⟩
  rw [mul_comm (ite _ _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (cellCount_nonneg _ _ _)
  simpa only [hiff] using hb

end Goldbach1745928.V7.Transfer
