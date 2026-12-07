import Goldbach1745928.V7.Transfer.DistExpand

/-!
# V7 §3.6: supports and sizes of the three modulus groups

For a group `l` of items of a legal piece, `grp N P l` is supported on
`1 ≤ q ≤ N^{∑ exps}` with `(q, N) = 1`, and (if `l` is a sub-multiset of the items)
`|grp N P l q| ≤ (#cells)!`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem itemExp_nonneg (N : ℕ) {P : Piece} (hP : 0 < P.eps) (o : Option Cell) :
    0 ≤ itemExp N P o := by
  cases o with
  | none => exact hP.le
  | some c => exact div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

/-- Support of a single item. -/
theorem item_supp {δ ε₀ : ℝ} {N Q : ℕ} (hN : 2 ≤ N) {P : Piece} (hP : P.Legal δ ε₀ N Q)
    (o : Option Cell) {q : ℕ} (hq : itemAF N P o q ≠ 0) :
    1 ≤ q ∧ (q : ℝ) ≤ (N : ℝ) ^ itemExp N P o ∧ q.Coprime N := by
  cases o with
  | none =>
    have hq' : smallAF P q ≠ 0 := hq
    have h0 : q ≠ 0 := fun h => hq' (by simp [smallAF, h])
    have : P.small q ≠ 0 := by
      intro h; apply hq'; show (if q = 0 then 0 else P.small q) = 0; rw [if_neg h0, h]
    exact hP.small_supp q this
  | some c =>
    have hq' : cellAF N c q ≠ 0 := hq
    rw [cellAF_apply] at hq'
    have hm : q ∈ (Ico c.lo c.hi).filter (· ∈ allowedPrimes N) := by
      by_contra h; exact hq' (if_neg h)
    simp only [Finset.mem_filter, Finset.mem_Ico, allowedPrimes, Finset.mem_range] at hm
    obtain ⟨⟨_, hhi⟩, _, hp, _, hnd⟩ := hm
    refine ⟨hp.one_lt.le, ?_, (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
    have hhipos : (0 : ℝ) < c.hi := by exact_mod_cast (show 0 < c.hi by omega)
    show (q : ℝ) ≤ (N : ℝ) ^ (Real.log c.hi / Real.log N)
    rw [Real.rpow_def_of_pos hNpos, mul_div_cancel₀ _ hlogN.ne', Real.exp_log hhipos]
    exact_mod_cast hhi.le

theorem grp_supp {δ ε₀ : ℝ} {N Q : ℕ} (hN : 2 ≤ N) {P : Piece} (hP : P.Legal δ ε₀ N Q)
    (l : List (Option Cell)) {q : ℕ} (hq : grp N P l q ≠ 0) :
    1 ≤ q ∧ (q : ℝ) ≤ (N : ℝ) ^ (l.map (itemExp N P)).sum ∧ q.Coprime N := by
  induction l generalizing q with
  | nil =>
    have : q = 1 := by
      by_contra h; apply hq; simp [grp, h]
    subst this; simp
  | cons o l ih =>
    have hq' : (itemAF N P o * grp N P l) q ≠ 0 := by
      simpa [grp, List.map_cons, List.prod_cons] using hq
    rw [ArithmeticFunction.mul_apply] at hq'
    obtain ⟨x, hx, hfx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq'
    obtain ⟨hx1, hq0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    obtain ⟨_, a2, a3⟩ := item_supp hN hP o (left_ne_zero_of_mul hfx)
    obtain ⟨_, b2, b3⟩ := ih (right_ne_zero_of_mul hfx)
    refine ⟨Nat.one_le_iff_ne_zero.mpr hq0, ?_, hx1 ▸ Nat.Coprime.mul_left a3 b3⟩
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [List.map_cons, List.sum_cons, Real.rpow_add hNpos, ← hx1, Nat.cast_mul]
    exact mul_le_mul a2 b2 (by positivity) (by positivity)

/-- `Piece.coeff_abs_le` with only the three facts it uses. -/
theorem cellSmall_sum_abs_le {N : ℕ} {eps : ℝ} {cs : List Cell} {small : ℕ → ℝ}
    (hsupp : ∀ e, small e ≠ 0 → 1 ≤ e ∧ (e : ℝ) ≤ (N : ℝ) ^ eps ∧ e.Coprime N)
    (hbdd : ∀ e, |small e| ≤ 1)
    (hco : ∀ c ∈ cs, ∀ p e : ℕ, p.Prime → c.lo ≤ p → small e ≠ 0 → ¬ p ∣ e) (d : ℕ) :
    |∑ qe ∈ d.divisorsAntidiagonal, cellCount N cs qe.1 * small qe.2| ≤
      (cs.length.factorial : ℝ) := by
  set f : ℕ × ℕ → ℝ := fun qe => cellCount N cs qe.1 * small qe.2
  by_cases hex : ∃ x ∈ d.divisorsAntidiagonal, f x ≠ 0
  · obtain ⟨x, hx, hfx⟩ := hex
    have huniq : ∀ y ∈ d.divisorsAntidiagonal, y ≠ x → f y = 0 := by
      intro y hy hyx
      by_contra hfy
      apply hyx
      have hy' := Nat.mem_divisorsAntidiagonal.mp hy
      have hx' := Nat.mem_divisorsAntidiagonal.mp hx
      have hyc : cellCount N cs y.1 ≠ 0 := left_ne_zero_of_mul hfy
      have hys : small y.2 ≠ 0 := right_ne_zero_of_mul hfy
      have hxc : cellCount N cs x.1 ≠ 0 := left_ne_zero_of_mul hfx
      have hxs : small x.2 ≠ 0 := right_ne_zero_of_mul hfx
      obtain ⟨hy1, hy2, _⟩ := hsupp _ hys
      obtain ⟨hx1, hx2, _⟩ := hsupp _ hxs
      have c1 : y.1.Coprime x.2 := cellProd_coprime hco hyc hxs
      have c2 : x.1.Coprime y.2 := cellProd_coprime hco hxc hys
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
    show |cellCount N cs x.1 * small x.2| ≤ _
    rw [abs_mul, abs_of_nonneg (cellCount_nonneg _ _ _)]
    calc cellCount N cs x.1 * |small x.2| ≤ (cs.length.factorial : ℝ) * 1 :=
          mul_le_mul (cellCount_le_factorial _ _ _) (hbdd _) (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  · push Not at hex
    rw [Finset.sum_eq_zero hex, abs_zero]
    positivity

theorem grp_abs_le {δ ε₀ : ℝ} {N Q : ℕ} {P : Piece} (hP : P.Legal δ ε₀ N Q)
    {l : List (Option Cell)} (hl : l.Subperm P.items) (q : ℕ) :
    |grp N P l q| ≤ (P.cells.length.factorial : ℝ) := by
  obtain ⟨l', hperm, hsub⟩ := hl
  have hg : grp N P l = grp N P l' := by
    unfold grp; exact (hperm.map _).prod_eq.symm
  rw [hg]
  unfold Piece.items at hsub
  obtain ⟨l1, l2, rfl, h1, h2⟩ := List.sublist_append_iff.mp hsub
  obtain ⟨cs, hcs, rfl⟩ := List.sublist_map_iff.mp h1
  have hlen : (cs.length.factorial : ℝ) ≤ (P.cells.length.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hcs.length_le
  have hcm : (cs.map some).map (itemAF N P) = cs.map (cellAF N) := by
    simp [List.map_map, Function.comp_def, itemAF]
  refine le_trans ?_ hlen
  rcases List.sublist_singleton.mp h2 with rfl | rfl
  · simp only [grp, List.map_append, List.prod_append, hcm, List.map_nil, List.prod_nil,
      mul_one]
    rw [← cellCount_eq_prod, abs_of_nonneg (cellCount_nonneg _ _ _)]
    exact cellCount_le_factorial _ _ _
  · simp only [grp, List.map_append, List.prod_append, hcm, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    show |((cs.map (cellAF N)).prod * smallAF P) q| ≤ _
    rw [ArithmeticFunction.mul_apply]
    have : ∑ x ∈ q.divisorsAntidiagonal, (cs.map (cellAF N)).prod x.1 * smallAF P x.2 =
        ∑ x ∈ q.divisorsAntidiagonal, cellCount N cs x.1 * P.small x.2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨hx1, hd⟩ := Nat.mem_divisorsAntidiagonal.mp hx
      have hx2 : x.2 ≠ 0 := by intro h0; apply hd; rw [← hx1, h0, mul_zero]
      rw [cellCount_eq_prod]
      congr 1
      show (if x.2 = 0 then 0 else P.small x.2) = P.small x.2
      rw [if_neg hx2]
    rw [this]
    exact cellSmall_sum_abs_le hP.small_supp hP.small_bdd
      (fun c hc => hP.cell_coprime c (hcs.subset hc)) q

end Goldbach1745928.V7.Transfer
