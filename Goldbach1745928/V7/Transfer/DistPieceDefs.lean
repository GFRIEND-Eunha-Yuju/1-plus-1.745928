import Goldbach1745928.V7.Transfer.DistBV

/-!
# V7 §3.6–§3.9: one legal piece, elementary layer

* `cellCount_le_factorial`: `γ_cells(q) ≤ (#cells)!` (unique factorization).
* `Piece.coeff_abs_le`: `|coef·(γ * λ₀)(d)| ≤ |coef|·(#cells)!`, since the cell primes lie
  above `N^eps ≥ e` and the split `d = q·e` is unique.
* `disc_eq_trueDisc_add`: the box discrepancy with main term `X/φ(d)` equals the
  discrepancy `trueDisc` with the true main term `X_d/φ(d)`,
  `X_d = #{p ∈ 𝓑 : (∏p, d) = 1}`, plus the mean-replacement error.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-- The admissible margin range for the distribution side: `δ ≤ κ/4` (so the
smallest prime scale `N^κ` is a medium slot candidate) and `δ ≤ 1/1000`
(absence of a medium slot, `36δ` budget). -/
noncomputable def deltaMax (κ : ℝ) : ℝ := min (κ / 4) (1 / 1000)

theorem deltaMax_pos {κ : ℝ} (hκ : 0 < κ) : 0 < deltaMax κ :=
  lt_min (by linarith) (by norm_num)


/-- `#{p ∈ 𝓑 : d ∣ N - ∏p}`. -/
noncomputable def boxCount {k : ℕ} (N : ℕ) (b : Box k) (d : ℕ) : ℝ :=
  ((b.tuples.filter fun p => d ∣ N - ∏ j, p j).card : ℝ)

/-- `X_d = #{p ∈ 𝓑 : (∏p, d) = 1}`. -/
noncomputable def boxCop {k : ℕ} (b : Box k) (d : ℕ) : ℝ :=
  ((b.tuples.filter fun p => (∏ j, p j).Coprime d).card : ℝ)

/-- The box discrepancy with the true main term `X_d/φ(d)` (Lichtman's `Δ`). -/
noncomputable def trueDisc {k : ℕ} (N Q : ℕ) (b : Box k) (c : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 Q, c d * (boxCount N b d - boxCop b d / (d.totient : ℝ))

/-- The mean-replacement error `∑_d c(d) (X_d - X)/φ(d)`. -/
noncomputable def meanErr {k : ℕ} (Q : ℕ) (b : Box k) (c : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 Q, c d * ((boxCop b d - b.card) / (d.totient : ℝ))

theorem cellTuples_mem {N : ℕ} {cs : List Cell} {ℓ : Fin cs.length → ℕ}
    (h : ℓ ∈ cellTuples N cs) (v : Fin cs.length) :
    (cs.get v).lo ≤ ℓ v ∧ ℓ v < (cs.get v).hi ∧ (ℓ v).Prime := by
  simp only [cellTuples, Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_Ico,
    allowedPrimes, Finset.mem_range] at h
  exact ⟨(h v).1.1, (h v).1.2, (h v).2.2.1⟩

/-- `γ_cells(q) ≤ (#cells)!`. -/
theorem cellCount_le_factorial (N : ℕ) (cs : List Cell) (q : ℕ) :
    cellCount N cs q ≤ (cs.length.factorial : ℝ) := by
  unfold cellCount
  norm_cast
  set fib := (cellTuples N cs).filter fun ℓ => ∏ v, ℓ v = q
  have hperm : ∀ ℓ ∈ fib, (List.ofFn ℓ).Perm q.primeFactorsList := by
    intro ℓ hℓ
    obtain ⟨hm, hq⟩ := Finset.mem_filter.mp hℓ
    refine Nat.primeFactorsList_unique (by rw [List.prod_ofFn, hq]) fun p hp => ?_
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hp
    exact (cellTuples_mem hm v).2.2
  by_cases hne : fib.Nonempty
  · obtain ⟨ℓ₀, hℓ₀⟩ := hne
    have hlen : q.primeFactorsList.length = cs.length := by
      rw [← (hperm ℓ₀ hℓ₀).length_eq, List.length_ofFn]
    calc fib.card = (fib.image List.ofFn).card :=
          (Finset.card_image_of_injective _ List.ofFn_injective).symm
      _ ≤ q.primeFactorsList.permutations.toFinset.card :=
          Finset.card_le_card fun xs hxs => by
            obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hxs
            exact List.mem_toFinset.mpr (List.mem_permutations.mpr (hperm ℓ hℓ))
      _ ≤ q.primeFactorsList.permutations.length := List.toFinset_card_le _
      _ = cs.length.factorial := by rw [List.length_permutations, hlen]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

theorem cellCount_nonneg (N : ℕ) (cs : List Cell) (q : ℕ) : 0 ≤ cellCount N cs q := by
  unfold cellCount; positivity

/-- A cell product with nonzero count is coprime to every `e` in the small support. -/
theorem cellProd_coprime {N : ℕ} {cs : List Cell} {small : ℕ → ℝ}
    (hco : ∀ c ∈ cs, ∀ p e : ℕ, p.Prime → c.lo ≤ p → small e ≠ 0 → ¬ p ∣ e) {q e : ℕ}
    (hq : cellCount N cs q ≠ 0) (he : small e ≠ 0) : q.Coprime e := by
  unfold cellCount at hq
  obtain ⟨ℓ, hℓ⟩ := Finset.card_ne_zero.mp (by exact_mod_cast hq)
  obtain ⟨hm, rfl⟩ := Finset.mem_filter.mp hℓ
  refine Nat.Coprime.prod_left fun v _ => ?_
  obtain ⟨h1, _, hp⟩ := cellTuples_mem hm v
  exact (Nat.Prime.coprime_iff_not_dvd hp).mpr
    (hco _ (List.get_mem _ _) _ _ hp h1 he)

/-- The product form of `Piece.Legal.cell_coprime`. -/
theorem Piece.Legal.cellCount_coprime {δ ε₀ : ℝ} {N Q : ℕ} {P : Piece} (hP : P.Legal δ ε₀ N Q)
    {q e : ℕ} (hq : cellCount N P.cells q ≠ 0) (he : P.small e ≠ 0) : q.Coprime e :=
  cellProd_coprime hP.cell_coprime hq he

/-- `|coef · (γ_cells * λ₀)(d)| ≤ |coef| · (#cells)!`. -/
theorem Piece.coeff_abs_le {δ ε₀ : ℝ} {N Q : ℕ} {P : Piece} (hP : P.Legal δ ε₀ N Q) (d : ℕ) :
    |P.coeff N d| ≤ |P.coef| * (P.cells.length.factorial : ℝ) := by
  unfold Piece.coeff
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  set f : ℕ × ℕ → ℝ := fun qe => cellCount N P.cells qe.1 * P.small qe.2
  by_cases hex : ∃ x ∈ d.divisorsAntidiagonal, f x ≠ 0
  · obtain ⟨x, hx, hfx⟩ := hex
    have huniq : ∀ y ∈ d.divisorsAntidiagonal, y ≠ x → f y = 0 := by
      intro y hy hyx
      by_contra hfy
      apply hyx
      have hy' := Nat.mem_divisorsAntidiagonal.mp hy
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      have hyc : cellCount N P.cells y.1 ≠ 0 := left_ne_zero_of_mul hfy
      have hys : P.small y.2 ≠ 0 := right_ne_zero_of_mul hfy
      have hxc : cellCount N P.cells x.1 ≠ 0 := left_ne_zero_of_mul hfx
      have hxs : P.small x.2 ≠ 0 := right_ne_zero_of_mul hfx
      obtain ⟨hy1, hy2, _⟩ := hP.small_supp _ hys
      obtain ⟨hx1, hx2, _⟩ := hP.small_supp _ hxs
      have c1 : y.1.Coprime x.2 := cellProd_coprime hP.cell_coprime hyc hxs
      have c2 : x.1.Coprime y.2 := cellProd_coprime hP.cell_coprime hxc hys
      have d1 : y.1 ∣ x.1 := c1.dvd_of_dvd_mul_right
        (by rw [hx'.1, ← hy'.1]; exact Dvd.intro _ rfl)
      have d2 : x.1 ∣ y.1 := c2.dvd_of_dvd_mul_right
        (by rw [hy'.1, ← hx'.1]; exact Dvd.intro _ rfl)
      have e1 : y.1 = x.1 := Nat.dvd_antisymm d1 d2
      have hx0 : x.1 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hx'; exact hx'.2 hx'.1.symm
      have e2 : y.2 = x.2 := by
        have := hy'.1.trans hx'.1.symm
        rw [e1] at this
        exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx0) this
      exact Prod.ext e1 e2
    rw [Finset.sum_eq_single_of_mem x hx huniq]
    show |cellCount N P.cells x.1 * P.small x.2| ≤ _
    rw [abs_mul, abs_of_nonneg (cellCount_nonneg _ _ _)]
    calc cellCount N P.cells x.1 * |P.small x.2| ≤ (P.cells.length.factorial : ℝ) * 1 :=
          mul_le_mul (cellCount_le_factorial _ _ _) (hP.small_bdd _) (abs_nonneg _)
            (by positivity)
      _ = _ := mul_one _
  · push Not at hex
    rw [Finset.sum_eq_zero hex, abs_zero]
    positivity

/-- **Mean replacement split**: `disc = trueDisc + meanErr`. -/
theorem disc_eq_trueDisc_add {k : ℕ} {N Q : ℕ} (b : Box k) {c : ℕ → ℝ}
    (hsupp : ∀ d, c d ≠ 0 → 1 ≤ d ∧ d ≤ Q) (hlt : ∀ p ∈ b.tuples, ∏ j, p j < N) :
    disc N Q b c = trueDisc N Q b c + meanErr Q b c := by
  have h1 : boxSieveSum N b c = ∑ d ∈ Icc 1 Q, c d * boxCount N b d := by
    unfold boxSieveSum
    rw [Finset.sum_congr rfl fun p hp => divSum_eq_Icc (by have := hlt p hp; omega) hsupp,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [boxCount, Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs <;> simp
  unfold disc meanDensity trueDisc meanErr
  rw [h1, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

end Goldbach1745928.V7.Transfer
