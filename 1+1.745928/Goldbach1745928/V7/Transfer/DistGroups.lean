import Goldbach1745928.V7.Transfer.DistPieceDefs

/-!
# V7 §3.6: regrouping a piece coefficient along a `Factorable` split

* `perm_map_lift`: a permutation of a mapped list lifts to the list.
* `cellAF`: one prime cell as an arithmetic function; `cellCount N cs = (cs.map cellAF).prod`
  in the Dirichlet ring `ArithmeticFunction ℝ`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem perm_map_lift {α β : Type*} (f : α → β) {L m : List β} (h : L.Perm m) :
    ∀ l : List α, L = l.map f → ∃ l', l.Perm l' ∧ l'.map f = m := by
  induction h with
  | nil => intro l hl; exact ⟨l, List.Perm.refl _, hl.symm⟩
  | cons x _ ih =>
    intro l hl
    match l, hl with
    | y :: l₁, hl =>
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨l₁', h1, h2⟩ := ih l₁ hl.2
      exact ⟨y :: l₁', h1.cons y, by simp [h2, hl.1]⟩
  | swap x y L =>
    intro l hl
    match l, hl with
    | a :: b :: l₁, hl =>
      simp only [List.map_cons, List.cons.injEq] at hl
      exact ⟨b :: a :: l₁, List.Perm.swap b a l₁, by simp [hl.1, hl.2.1, hl.2.2]⟩
  | trans _ _ ih1 ih2 =>
    intro l hl
    obtain ⟨l', h1, h2⟩ := ih1 l hl
    obtain ⟨l'', h3, h4⟩ := ih2 l' h2.symm
    exact ⟨l'', h1.trans h3, h4⟩

/-- The prime indicator of one cell, as an arithmetic function. -/
noncomputable def cellAF (N : ℕ) (c : Cell) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ (Ico c.lo c.hi).filter (· ∈ allowedPrimes N) then 1 else 0, by
    simp only [Finset.mem_filter, allowedPrimes, Finset.mem_range]
    split_ifs with h
    · exact absurd h.2.2.1 Nat.not_prime_zero
    · rfl⟩

theorem cellAF_apply (N : ℕ) (c : Cell) (n : ℕ) :
    cellAF N c n = if n ∈ (Ico c.lo c.hi).filter (· ∈ allowedPrimes N) then 1 else 0 := rfl

theorem cellCount_nil (N q : ℕ) : cellCount N [] q = if q = 1 then 1 else 0 := by
  unfold cellCount cellTuples
  have : (Fintype.piFinset fun v : Fin ([] : List Cell).length =>
      (Ico (([] : List Cell).get v).lo (([] : List Cell).get v).hi).filter (· ∈ allowedPrimes N)) =
      {fun v => Fin.elim0 v} := by
    ext ℓ; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · intro _; funext v; exact Fin.elim0 v
    · intro _ v; exact Fin.elim0 v
  rw [this]
  by_cases hq : q = 1
  · subst hq; simp
  · rw [if_neg hq]
    simp only [Finset.filter_singleton]
    have : ¬ (∏ x : Fin ([] : List Cell).length, (Fin.elim0 x : ℕ)) = q := by
      have : IsEmpty (Fin ([] : List Cell).length) := Fin.isEmpty'
      rw [Fintype.prod_empty]; exact Ne.symm hq
    rw [if_neg this]; simp

theorem cellCount_cons (N : ℕ) (c : Cell) (cs : List Cell) (q : ℕ) :
    cellCount N (c :: cs) q =
      ∑ x ∈ q.divisorsAntidiagonal, cellAF N c x.1 * cellCount N cs x.2 := by
  set S := (Ico c.lo c.hi).filter (· ∈ allowedPrimes N) with hS
  -- the tuples of `c :: cs` are `Fin.cons a ℓ'`
  have hsplit : ∀ g : ℕ → ℝ, ∑ ℓ ∈ cellTuples N (c :: cs), g (∏ v, ℓ v) =
      ∑ a ∈ S, ∑ ℓ' ∈ cellTuples N cs, g (a * ∏ v, ℓ' v) := by
    intro g
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun ℓ => (ℓ 0, Fin.tail ℓ)) (fun x => Fin.cons x.1 x.2)
      ?_ ?_ ?_ ?_ ?_
    · intro ℓ hℓ
      simp only [cellTuples, Fintype.mem_piFinset] at hℓ
      simp only [Finset.mem_product, cellTuples, Fintype.mem_piFinset]
      exact ⟨hℓ 0, fun v => hℓ v.succ⟩
    · intro x hx
      simp only [Finset.mem_product, cellTuples, Fintype.mem_piFinset] at hx
      simp only [cellTuples, Fintype.mem_piFinset]
      intro v
      refine Fin.cases ?_ (fun w => ?_) v
      · have := hx.1; rw [hS, Finset.mem_filter, Finset.mem_Ico] at this; simpa using this
      · simpa using hx.2 w
    · intro ℓ _; exact Fin.cons_self_tail ℓ
    · intro x _; simp
    · intro ℓ _
      exact congrArg g (Fin.prod_univ_succ (n := cs.length) ℓ)
  have hl : cellCount N (c :: cs) q = ∑ ℓ ∈ cellTuples N (c :: cs),
      (if (∏ v, ℓ v) = q then (1 : ℝ) else 0) := by
    rw [cellCount, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    split_ifs <;> simp
  have hr : ∀ y, cellCount N cs y = ∑ ℓ' ∈ cellTuples N cs,
      (if (∏ v, ℓ' v) = y then (1 : ℝ) else 0) := by
    intro y
    rw [cellCount, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    split_ifs <;> simp
  rw [hl, hsplit (fun n => if n = q then (1 : ℝ) else 0)]
  have hrhs : ∀ x ∈ q.divisorsAntidiagonal, cellAF N c x.1 * cellCount N cs x.2 =
      ∑ a ∈ S, ∑ ℓ' ∈ cellTuples N cs,
        (if (a, ∏ v, ℓ' v) = x then (1 : ℝ) else 0) := by
    intro x _
    rw [cellAF_apply, hr, ← hS]
    by_cases hx : x.1 ∈ S
    · rw [if_pos hx, one_mul, Finset.sum_eq_single_of_mem x.1 hx]
      · refine Finset.sum_congr rfl fun ℓ' _ => ?_
        by_cases h : ∏ v, ℓ' v = x.2
        · rw [if_pos h, if_pos (show (x.1, ∏ v, ℓ' v) = x from Prod.ext rfl h)]
        · rw [if_neg h, if_neg (fun h' => h (congrArg Prod.snd h'))]
      · intro a _ hax
        exact Finset.sum_eq_zero fun ℓ' _ => if_neg (fun h' => hax (congrArg Prod.fst h'))
    · rw [if_neg hx, zero_mul]
      symm
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun ℓ' _ => ?_
      exact if_neg (fun (h' : (a, ∏ v, ℓ' v) = x) => hx (h' ▸ ha))
  rw [Finset.sum_congr rfl hrhs]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ' hℓ' => ?_
  rw [Finset.sum_ite_eq]
  simp only [Nat.mem_divisorsAntidiagonal]
  have hpos : a * ∏ v, ℓ' v ≠ 0 := by
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
    · rw [hS, Finset.mem_filter, allowedPrimes, Finset.mem_filter] at ha
      exact ha.2.2.1.ne_zero
    · simp only [cellTuples, Fintype.mem_piFinset, Finset.mem_filter, allowedPrimes] at hℓ'
      exact (hℓ' v).2.2.1.ne_zero
  by_cases h : a * ∏ v, ℓ' v = q
  · rw [if_pos ⟨h, h ▸ hpos⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.1), if_neg h]

theorem cellCount_eq_prod (N : ℕ) (cs : List Cell) (q : ℕ) :
    cellCount N cs q = (cs.map (cellAF N)).prod q := by
  induction cs generalizing q with
  | nil =>
    rw [cellCount_nil]; simp [ArithmeticFunction.one_apply]
  | cons c cs ih =>
    rw [cellCount_cons, List.map_cons, List.prod_cons, ArithmeticFunction.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ih]

/-- The small-prime coefficient as an arithmetic function (`λ₀(0) = 0` is forced). -/
noncomputable def smallAF (P : Piece) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else P.small n, by simp⟩

/-- A modulus item: a prime cell, or the small-prime coefficient. -/
noncomputable def itemAF (N : ℕ) (P : Piece) : Option Cell → ArithmeticFunction ℝ
  | some c => cellAF N c
  | none => smallAF P

/-- The exponent of an item. -/
noncomputable def itemExp (N : ℕ) (P : Piece) : Option Cell → ℝ
  | some c => Real.log c.hi / Real.log N
  | none => P.eps

/-- The item list of a piece. -/
def Piece.items (P : Piece) : List (Option Cell) := P.cells.map some ++ [none]

theorem Piece.exps_eq (N : ℕ) (P : Piece) : P.exps N = P.items.map (itemExp N P) := by
  simp [Piece.exps, Piece.items, itemExp, Function.comp_def]

theorem Piece.coeff_eq_prod (N : ℕ) (P : Piece) (d : ℕ) :
    P.coeff N d = P.coef * (P.items.map (itemAF N P)).prod d := by
  have h1 : ((P.cells.map some).map (itemAF N P)) = P.cells.map (cellAF N) := by
    simp [List.map_map, Function.comp_def, itemAF]
  have h2 : (([none] : List (Option Cell)).map (itemAF N P)).prod = smallAF P := by
    simp [itemAF]
  unfold Piece.coeff Piece.items
  rw [List.map_append, List.prod_append, h1, h2, ArithmeticFunction.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨hx1, hd⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have hx2 : x.2 ≠ 0 := by intro h0; apply hd; rw [← hx1, h0, mul_zero]
  rw [cellCount_eq_prod]
  congr 1
  show P.small x.2 = if x.2 = 0 then 0 else P.small x.2
  rw [if_neg hx2]

/-- The product of a group of items. -/
noncomputable def grp (N : ℕ) (P : Piece) (l : List (Option Cell)) : ArithmeticFunction ℝ :=
  (l.map (itemAF N P)).prod

/-- **Regrouping** along the `Factorable` split at the first scale `u`. -/
theorem Piece.regroup {δ ε₀ : ℝ} {N Q : ℕ} {P : Piece} (hP : P.Legal δ ε₀ N Q) {u : ℝ}
    (hu1 : 3 * δ ≤ u) (hu2 : u ≤ 1 / 3 + δ / 4) :
    ∃ la lb lc : List (Option Cell), P.items.Perm (la ++ lb ++ lc) ∧
      ModulusFactorization.FactorBounds δ (1 + δ) (u - δ) (la.map (itemExp N P)).sum
        (lb.map (itemExp N P)).sum (lc.map (itemExp N P)).sum ∧
      ∀ d, P.coeff N d = P.coef * (grp N P la * grp N P lb * grp N P lc) d := by
  obtain ⟨a, b, c, hperm, hfb⟩ := hP.factorable u hu1 hu2
  rw [Piece.exps_eq] at hperm
  obtain ⟨l', hl', hmap⟩ := perm_map_lift (itemExp N P) hperm P.items rfl
  -- split `l'` along `a ++ b ++ c`
  have hlen : l'.length = a.length + b.length + c.length := by
    rw [← List.length_map (f := itemExp N P), hmap]; simp only [List.length_append]
  set la := l'.take a.length
  set lb := (l'.drop a.length).take b.length
  set lc := (l'.drop a.length).drop b.length
  have hl'eq : l' = la ++ lb ++ lc := by
    simp only [la, lb, lc, List.append_assoc, List.take_append_drop]
  have hma : la.map (itemExp N P) = a := by
    simp only [la, List.map_take, hmap, List.append_assoc, List.take_left']
  have hmb : lb.map (itemExp N P) = b := by
    simp only [lb, List.map_take, List.map_drop, hmap, List.append_assoc, List.drop_left',
      List.take_left']
  have hmc : lc.map (itemExp N P) = c := by
    simp only [lc, List.map_drop, hmap, List.append_assoc, List.drop_left']
  refine ⟨la, lb, lc, (hl'eq ▸ hl' : P.items.Perm (la ++ lb ++ lc)), by rw [hma, hmb, hmc]; exact hfb,
    fun d => ?_⟩
  rw [Piece.coeff_eq_prod, ((hl'eq ▸ hl' : P.items.Perm (la ++ lb ++ lc))).map (itemAF N P)
    |>.prod_eq]
  simp [grp, List.map_append, List.prod_append, mul_assoc]

end Goldbach1745928.V7.Transfer
