import Goldbach1745928.V7.Transfer.LowerFLMean
import Goldbach1745928.V7.Transfer.UpperJoin

/-!
# Upper certificate (A): mean density of a piece with an arbitrary small weight

* `piece_mean_gen`: for a box piece `⟨B.cells, 1, sm, eps⟩` with `sm` supported on divisors of
  `flP N ξ` and `ξ ≤ a`, `∑_{d ≤ Q} coeff/φ = (∑_{ℓ ∈ B} 1/φ(∏ℓ)) · ∑_{e ∣ P} sm(e)/φ(e)`.
* `box_totient_le`: `∑_{ℓ ∈ B} 1/φ(∏ℓ) ≤ ∏_i ∑_{p ∈ cell i} ν_N(p)` (no ordering needed).
-/

open Finset
open scoped Classical
open Goldbach1745928.PrimeReciprocalMass

namespace Goldbach1745928.V7.Transfer

/-- `∑_{e ∣ P} sm(e)/φ(e)`. -/
noncomputable def smallMass (N : ℕ) (ξ : ℝ) (sm : ℕ → ℝ) : ℝ :=
  ∑ e ∈ (flP N ξ).divisors, sm e / (e.totient : ℝ)

theorem piece_coeff_eq_gen {r : ℕ} (N : ℕ) (sm : ℕ → ℝ) (eps : ℝ) (B : EBox r) {d : ℕ}
    (hd : d ≠ 0) :
    (⟨B.cells N, 1, sm, eps⟩ : Piece).coeff N d = ∑ ℓ ∈ cellTuples N (B.cells N),
      if (∏ v, ℓ v) ∣ d then sm (d / ∏ v, ℓ v) else 0 := by
  unfold Piece.coeff
  simp only [one_mul]
  have hγ : ∀ q, cellCount N (B.cells N) q =
      ∑ ℓ ∈ cellTuples N (B.cells N), if (∏ v, ℓ v) = q then (1 : ℝ) else 0 := by
    intro q; unfold cellCount; rw [Finset.sum_boole]
  simp_rw [hγ, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Nat.sum_divisorsAntidiagonal (f := fun a b => (if (∏ v, ℓ v) = a then (1 : ℝ) else 0) *
    sm b)]
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp only [Nat.mem_divisors, hd, and_true, ne_eq, not_false_eq_true]

theorem fiber_mean_gen {N : ℕ} {ξ : ℝ} {sm : ℕ → ℝ} (hsupp : ∀ e, sm e ≠ 0 → e ∣ flP N ξ)
    {Q q : ℕ} (hq : 0 < q) (hqP : q.Coprime (flP N ξ)) (hQ : ∀ e, sm e ≠ 0 → q * e ≤ Q) :
    ∑ d ∈ Icc 1 Q, (if q ∣ d then sm (d / q) else 0) / (d.totient : ℝ) =
      1 / (q.totient : ℝ) * smallMass N ξ sm := by
  have hP0 : flP N ξ ≠ 0 :=
    MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig.goldbachS1ProdPrimes_ne_zero _ _
  unfold smallMass
  rw [Finset.mul_sum]
  have hterm : ∀ e ∈ (flP N ξ).divisors, 1 / (q.totient : ℝ) * (sm e / e.totient) =
      sm e / ((q * e).totient : ℝ) := by
    intro e he
    have hcop : q.Coprime e := hqP.coprime_dvd_right (Nat.dvd_of_mem_divisors he)
    rw [Nat.totient_mul hcop, Nat.cast_mul]; ring
  rw [Finset.sum_congr rfl hterm]
  symm
  refine Finset.sum_bij_ne_zero (fun e _ _ => q * e) ?_ ?_ ?_ ?_
  · intro e he hne
    have hl : sm e ≠ 0 := fun h0 => hne (by rw [h0, zero_div])
    have he0 : 0 < e := Nat.pos_of_mem_divisors he
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos hq he0).ne', hQ e hl⟩
  · intro e₁ _ _ e₂ _ _ h
    exact Nat.eq_of_mul_eq_mul_left hq h
  · intro d hd hne
    have hd1 := (Finset.mem_Icc.mp hd).1
    by_cases hqd : q ∣ d
    · rw [if_pos hqd] at hne
      have hl : sm (d / q) ≠ 0 := fun h0 => hne (by rw [h0, zero_div])
      have he : d / q ∈ (flP N ξ).divisors := Nat.mem_divisors.mpr ⟨hsupp _ hl, hP0⟩
      have hqe : q * (d / q) = d := Nat.mul_div_cancel' hqd
      refine ⟨d / q, he, ?_, hqe⟩
      rw [hqe]
      exact div_ne_zero hl (by exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne')
    · rw [if_neg hqd, zero_div] at hne; exact absurd rfl hne
  · intro e he _
    rw [if_pos (Dvd.intro e rfl), Nat.mul_div_cancel_left _ hq]

/-- **Mean density of a box piece with small weight `sm`.** -/
theorem piece_mean_gen {r : ℕ} {N : ℕ} (hN : 1 < N) {ξ : ℝ} {sm : ℕ → ℝ}
    (hsupp : ∀ e, sm e ≠ 0 → e ∣ flP N ξ) (eps : ℝ) (B : EBox r) (ha : ∀ i, ξ ≤ B.a i) {Q : ℕ}
    (hQ : ∀ ℓ ∈ cellTuples N (B.cells N), ∀ e, sm e ≠ 0 → (∏ v, ℓ v) * e ≤ Q) :
    ∑ d ∈ Icc 1 Q, (⟨B.cells N, 1, sm, eps⟩ : Piece).coeff N d / (d.totient : ℝ) =
      (∑ ℓ ∈ B.tuples N, 1 / ((∏ i, ℓ i).totient : ℝ)) * smallMass N ξ sm := by
  have h1 : ∀ d ∈ Icc 1 Q, (⟨B.cells N, 1, sm, eps⟩ : Piece).coeff N d / (d.totient : ℝ) =
      ∑ ℓ ∈ cellTuples N (B.cells N), (if (∏ v, ℓ v) ∣ d then sm (d / ∏ v, ℓ v)
        else 0) / (d.totient : ℝ) := by
    intro d hd
    rw [piece_coeff_eq_gen N sm eps B (by have := (Finset.mem_Icc.mp hd).1; omega),
      Finset.sum_div]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ ℓ ∈ cellTuples N (B.cells N),
      ∑ d ∈ Icc 1 Q, (if (∏ v, ℓ v) ∣ d then sm (d / ∏ v, ℓ v) else 0) /
        (d.totient : ℝ) = 1 / ((∏ v, ℓ v).totient : ℝ) * smallMass N ξ sm := by
    intro ℓ hℓ
    have hq0 : 0 < ∏ v, ℓ v :=
      Finset.prod_pos fun v _ => (cellTuples_mem hℓ v).2.2.pos
    exact fiber_mean_gen hsupp hq0 (cellCount_coprime_flP hN ha (cellCount_prod_ne_zero hℓ))
      (hQ ℓ hℓ)
  rw [Finset.sum_congr rfl h2, ← Finset.sum_mul]
  congr 1
  rw [← sum_cellTuples_eq hN B (fun ℓ => 1 / ((∏ i, ℓ i).totient : ℝ))]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [show (∏ i, ℓ (Fin.cast List.length_ofFn.symm i)) = ∏ v, ℓ v from
    Fintype.prod_equiv (finCongr List.length_ofFn.symm) _ _ fun _ => rfl]

theorem totient_prod_ge {ι : Type*} (s : Finset ι) (ℓ : ι → ℕ) (hp : ∀ i ∈ s, (ℓ i).Prime) :
    ∏ i ∈ s, ((ℓ i : ℝ) - 1) ≤ ((∏ i ∈ s, ℓ i).totient : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have hpj := hp j (Finset.mem_insert_self _ _)
    have h1 := ih fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have h2 : ((ℓ j).totient : ℝ) * ((∏ i ∈ s, ℓ i).totient : ℝ) ≤
        ((ℓ j * ∏ i ∈ s, ℓ i).totient : ℝ) := by exact_mod_cast Nat.totient_super_multiplicative _ _
    rw [Nat.totient_prime hpj, Nat.cast_sub hpj.one_lt.le, Nat.cast_one] at h2
    have h0 : (0 : ℝ) ≤ ∏ i ∈ s, ((ℓ i : ℝ) - 1) := Finset.prod_nonneg fun i hi => by
      have := (hp i (Finset.mem_insert_of_mem hi)).one_lt
      have : (1 : ℝ) < ℓ i := by exact_mod_cast this
      linarith
    have hj1 : (0 : ℝ) ≤ (ℓ j : ℝ) - 1 := by
      have : (1 : ℝ) < ℓ j := by exact_mod_cast hpj.one_lt
      linarith
    nlinarith

/-- `∑_{ℓ ∈ B} 1/φ(∏ℓ) ≤ ∏_i ∑_{p} ν_N(p)`. -/
theorem box_totient_le {r : ℕ} {N : ℕ} (hN : 1 < N) (B : EBox r) (hb : ∀ i, B.b i ≤ 1) :
    ∑ ℓ ∈ B.tuples N, 1 / ((∏ i, ℓ i).totient : ℝ) ≤
      ∏ i, ∑ p ∈ exponentPrimes N (B.a i) (B.b i), localDensity N p := by
  have h1 : ∀ ℓ ∈ B.tuples N, 1 / ((∏ i, ℓ i).totient : ℝ) ≤ ∏ i, 1 / ((ℓ i : ℝ) - 1) := by
    intro ℓ hℓ
    obtain ⟨hm1, -⟩ := Finset.mem_filter.mp hℓ
    have hp : ∀ i ∈ (Finset.univ : Finset (Fin r)), (ℓ i).Prime := fun i _ =>
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hm1 i)).2.1
    have hpos : 0 < ∏ i, ((ℓ i : ℝ) - 1) := Finset.prod_pos fun i hi => by
      have : (1 : ℝ) < ℓ i := by exact_mod_cast (hp i hi).one_lt
      linarith
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
    exact one_div_le_one_div_of_le hpos (totient_prod_ge _ ℓ hp)
  refine (Finset.sum_le_sum h1).trans (le_of_eq ?_)
  simp_rw [← cellSum_eq hN (hb _)]
  rw [Finset.prod_univ_sum, EBox.tuples_eq_pi]

end Goldbach1745928.V7.Transfer
