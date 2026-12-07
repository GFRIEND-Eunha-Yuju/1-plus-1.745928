import Goldbach1745928.V7.Transfer.LargeNMDefs

/-!
# V7 `lem:no-medium-slot`: factor products (support, permutation, size)
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem prodFac_append (z : ℝ) (Y : ℕ) (l l' : List (SlotKind × ℕ)) :
    prodFac z Y (l ++ l') = prodFac z Y l * prodFac z Y l' := by
  unfold prodFac; rw [List.map_append, List.prod_append]

theorem prodFac_perm (z : ℝ) (Y : ℕ) {l l' : List (SlotKind × ℕ)} (h : l.Perm l') :
    prodFac z Y l = prodFac z Y l' := by
  unfold prodFac; exact (h.map _).prod_eq

theorem prodFac_eq_zero_of_mem {z : ℝ} {Y : ℕ} {l : List (SlotKind × ℕ)} {f : SlotKind × ℕ}
    (hf : f ∈ l) (h0 : facAF z Y f = 0) : prodFac z Y l = 0 := by
  unfold prodFac; exact List.prod_eq_zero (List.mem_map.2 ⟨f, hf, h0⟩)

theorem facAF_mob_eq_zero {z : ℝ} {Y r : ℕ} (h : (Y : ℝ) < (2 : ℝ) ^ r / 2) :
    facAF z Y (.mob, r) = 0 := by
  ext n
  rw [facAF_apply, ArithmeticFunction.zero_apply, if_neg]
  rintro ⟨hn, -, hY⟩
  have h1 := (mem_dy.1 hn).1
  have h2 : (n : ℝ) ≤ Y := by exact_mod_cast hY rfl
  linarith

/-- Support of a factor product: `∏ 2^r/2 ≤ n ≤ ∏ 2^r`. -/
theorem prodFac_supp {z : ℝ} {Y : ℕ} (l : List (SlotKind × ℕ)) {n : ℕ}
    (h : prodFac z Y l n ≠ 0) :
    (l.map fun f => (2 : ℝ) ^ f.2 / 2).prod ≤ n ∧ (n : ℝ) ≤ (l.map fun f => (2 : ℝ) ^ f.2).prod := by
  induction l generalizing n with
  | nil =>
    have hn : n = 1 := by
      by_contra hn; apply h
      simp [prodFac, hn]
    subst hn; simp
  | cons a t ih =>
    have h' : (facAF z Y a * prodFac z Y t) n ≠ 0 := by simpa [prodFac] using h
    rw [ArithmeticFunction.mul_apply] at h'
    obtain ⟨⟨d, e⟩, hde, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
    have ha : facAF z Y a d ≠ 0 := left_ne_zero_of_mul hne
    have hb : prodFac z Y t e ≠ 0 := right_ne_zero_of_mul hne
    have hd : d ∈ dy a.2 := by
      by_contra hd; apply ha; rw [facAF_apply, if_neg (fun h => hd h.1)]
    obtain ⟨hd1, hd2⟩ := mem_dy.1 hd
    obtain ⟨he1, he2⟩ := ih hb
    have hn : n = d * e := (Nat.mem_divisorsAntidiagonal.1 hde).1.symm
    simp only [List.map_cons, List.prod_cons]
    rw [hn, Nat.cast_mul]
    have h0 : (0 : ℝ) ≤ (t.map fun f => (2 : ℝ) ^ f.2 / 2).prod :=
      List.prod_nonneg fun x hx => by
        obtain ⟨f, -, rfl⟩ := List.mem_map.1 hx; positivity
    exact ⟨mul_le_mul hd1.le he1 h0 (Nat.cast_nonneg _),
      mul_le_mul hd2 he2 (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)⟩

theorem raw_abs_le_real {k : SlotKind} {x : ℕ} {X : ℝ} (hx : 1 ≤ x) (hxX : (x : ℝ) ≤ X) :
    |k.raw x| ≤ 1 + Real.log X := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hlX : Real.log x ≤ Real.log X := Real.log_le_log (by linarith) hxX
  cases k with
  | one => simp [SlotKind.raw]; linarith
  | mob =>
    simp only [SlotKind.raw]
    have : |(ArithmeticFunction.moebius x : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    linarith
  | log => simp only [SlotKind.raw]; rw [abs_of_nonneg hlx]; linarith

theorem facAF_abs_le {z : ℝ} {Y : ℕ} (f : SlotKind × ℕ) {X : ℝ} (hX : 1 ≤ X)
    (hf : (2 : ℝ) ^ f.2 ≤ X) (n : ℕ) :
    |facAF z Y f n| ≤ if n ∈ dy f.2 then 1 + Real.log X else 0 := by
  rw [facAF_apply]
  split_ifs with h1 h2 h2
  · obtain ⟨hn1, hn2⟩ := (by rw [dy_eq, Finset.mem_Ioc] at h1; exact ⟨by omega, by exact_mod_cast h1.1.2⟩ : 1 ≤ n ∧ (n : ℝ) ≤ 2 ^ f.2)
    exact raw_abs_le_real hn1 (hn2.trans hf)
  · exact absurd h1.1 h2
  · have := Real.log_nonneg hX; rw [abs_zero]; linarith
  · simp

/-- Pointwise divisor bound for factor products with all scales `≤ X`. -/
theorem prodFac_abs_le {z : ℝ} {Y : ℕ} (l : List (SlotKind × ℕ)) {X : ℝ} (hX : 1 ≤ X)
    (hl : ∀ f ∈ l, (2 : ℝ) ^ f.2 ≤ X) (n : ℕ) :
    |prodFac z Y l n| ≤ (1 + Real.log X) ^ l.length * (fouvryTau l.length n : ℝ) := by
  have hL : 0 ≤ 1 + Real.log X := by have := Real.log_nonneg hX; linarith
  induction l generalizing n with
  | nil =>
    have h1 : fouvryTau 0 = 1 := pow_zero _
    simp only [prodFac, List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_mul, h1,
      ArithmeticFunction.one_apply]
    split_ifs <;> simp
  | cons a t ih =>
    have ha : ∀ m, |facAF z Y a m| ≤ (1 + Real.log X) * (fouvryTau 1 m : ℝ) := by
      refine abs_le_tau_one (fun m => (facAF_abs_le a hX (hl a (by simp)) m).trans ?_)
      split_ifs <;> simp [hL]
    have := abs_mul_le_tau ha (ih (fun f hf => hl f (by simp [hf]))) n
    simp only [prodFac, List.map_cons, List.prod_cons] at this ⊢
    rw [List.length_cons]
    rw [pow_succ', Nat.add_comm t.length 1]; exact this

theorem l1_mul_le (f g : ArithmeticFunction ℝ) (M : ℕ) :
    ∑ n ∈ Ico 1 M, |(f * g) n| ≤ (∑ n ∈ Ico 1 M, |f n|) * ∑ n ∈ Ico 1 M, |g n| := by
  set I := Ico 1 M
  set T := (I ×ˢ I).filter fun x => x.1 * x.2 ∈ I
  have hmaps : ∀ x ∈ T, x.1 * x.2 ∈ I := fun x hx => (Finset.mem_filter.1 hx).2
  have hfib : ∀ n ∈ I, T.filter (fun x => x.1 * x.2 = n) = n.divisorsAntidiagonal := by
    intro n hn
    obtain ⟨hn1, hnM⟩ := Finset.mem_Ico.1 hn
    ext ⟨a, b⟩
    simp only [T, I, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
      Nat.mem_divisorsAntidiagonal]
    constructor
    · rintro ⟨-, h⟩; exact ⟨h, by omega⟩
    · rintro ⟨h, -⟩
      have ha : a ≠ 0 := by rintro rfl; simp at h; omega
      have hb : b ≠ 0 := by rintro rfl; simp at h; omega
      have h1 : a ≤ n := h ▸ Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hb)
      have h2 : b ≤ n := h ▸ Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero ha)
      exact ⟨⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega⟩, h⟩
  calc ∑ n ∈ I, |(f * g) n|
      ≤ ∑ n ∈ I, ∑ x ∈ T.filter (fun x => x.1 * x.2 = n), |f x.1| * |g x.2| := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [hfib n hn, ArithmeticFunction.mul_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp only [abs_mul]
    _ = ∑ x ∈ T, |f x.1| * |g x.2| := Finset.sum_fiberwise_of_maps_to hmaps _
    _ ≤ ∑ x ∈ I ×ˢ I, |f x.1| * |g x.2| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = _ := by rw [Finset.sum_product, Finset.sum_mul_sum]

/-- `ℓ¹` bound for factor products with all scales `≤ X`. -/
theorem prodFac_l1 {z : ℝ} {Y : ℕ} (l : List (SlotKind × ℕ)) {X : ℝ} (hX : 1 ≤ X)
    (hl : ∀ f ∈ l, (2 : ℝ) ^ f.2 ≤ X) (M : ℕ) :
    ∑ n ∈ Ico 1 M, |prodFac z Y l n| ≤ (X * (1 + Real.log X)) ^ l.length := by
  have hL : 0 ≤ 1 + Real.log X := by have := Real.log_nonneg hX; linarith
  induction l with
  | nil =>
    simp only [prodFac, List.map_nil, List.prod_nil, List.length_nil, pow_zero]
    calc ∑ n ∈ Ico 1 M, |(1 : ArithmeticFunction ℝ) n|
        = ∑ n ∈ Ico 1 M, if n = 1 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun n _ => by
            rw [ArithmeticFunction.one_apply]; split_ifs <;> simp
      _ ≤ 1 := by rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
  | cons a t ih =>
    have ha : ∑ n ∈ Ico 1 M, |facAF z Y a n| ≤ X * (1 + Real.log X) := by
      calc ∑ n ∈ Ico 1 M, |facAF z Y a n|
          ≤ ∑ n ∈ Ico 1 M, if n ∈ dy a.2 then 1 + Real.log X else 0 :=
            Finset.sum_le_sum fun n _ => facAF_abs_le a hX (hl a (by simp)) n
        _ = ((Ico 1 M ∩ dy a.2).card : ℝ) * (1 + Real.log X) := by
            rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
        _ ≤ X * (1 + Real.log X) := by
            refine mul_le_mul_of_nonneg_right ?_ hL
            have h1 : (Ico 1 M ∩ dy a.2).card ≤ 2 ^ a.2 := by
              refine (Finset.card_le_card Finset.inter_subset_right).trans ?_
              rw [dy_eq, Nat.card_Ioc]; exact Nat.sub_le _ _
            calc ((Ico 1 M ∩ dy a.2).card : ℝ) ≤ ((2 ^ a.2 : ℕ) : ℝ) := by exact_mod_cast h1
              _ ≤ X := by push_cast; exact hl a (by simp)
    have ht := ih (fun f hf => hl f (by simp [hf]))
    simp only [prodFac, List.map_cons, List.prod_cons] at ht ⊢
    rw [List.length_cons, pow_succ']
    exact (l1_mul_le _ _ M).trans (mul_le_mul ha ht (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (by positivity))

theorem raw_abs_le {k : SlotKind} {x N : ℕ} (hx : 1 ≤ x) (hxN : x ≤ N) :
    |k.raw x| ≤ 1 + Real.log N := by
  exact raw_abs_le_real hx (by exact_mod_cast hxN)

end Goldbach1745928.V7.Transfer
