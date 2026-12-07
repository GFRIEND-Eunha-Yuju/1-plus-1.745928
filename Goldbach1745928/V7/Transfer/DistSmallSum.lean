import Goldbach1745928.V7.Transfer.DistBilinear
import Goldbach1745928.V7.Transfer.DistSW
import Goldbach1745928.V7.Transfer.DistExpand

/-!
# V7 §3.6: the algebra of the small-slot bilinear form

Triple Dirichlet expansion, the rest-of-box multiplicity `restCnt`, dyadic
decomposition of `(0, 2^L]`, and the identification of one dyadic piece with
Lichtman's `prop52Sum`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.V7.Lichtman

/-- The dyadic block `dyadic (2^r/2)`, i.e. `(2^r/2, 2^r]`. -/
noncomputable def dy (r : ℕ) : Finset ℕ := dyadic ((2 : ℝ) ^ r / 2)

theorem mem_dy {r q : ℕ} : q ∈ dy r ↔ (2 : ℝ) ^ r / 2 < q ∧ (q : ℝ) ≤ 2 ^ r := by
  unfold dy
  rw [mem_dyadic (by positivity)]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;> linarith

theorem sum_mul3_apply (f g h : ArithmeticFunction ℝ) {S : Finset ℕ} {T R : ℕ}
    (hS : ∀ x ∈ S, 1 ≤ x ∧ x ≤ T) (hf : ∀ x, f x ≠ 0 → x ∈ S) (hg : ∀ x, g x ≠ 0 → x ∈ S)
    (hh : ∀ x, h x ≠ 0 → x ∈ S) (hR : T ^ 3 ≤ R) (F : ℕ → ℝ) :
    ∑ d ∈ Icc 1 R, (f * g * h) d * F d =
      ∑ x ∈ S, ∑ y ∈ S, ∑ z ∈ S, f x * g y * h z * F (x * y * z) := by
  have hfg : ∀ x, (f * g) x ≠ 0 → x ∈ Icc 1 (T ^ 2) := by
    intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; exact hx (by simp)
    rw [mul_apply_supp f g hf hg hx0] at hx
    obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    obtain ⟨c, hc, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hac : a * c = x := by by_contra h'; exact hne' (if_neg h')
    obtain ⟨a1, a2⟩ := hS a ha
    obtain ⟨c1, c2⟩ := hS c hc
    refine Finset.mem_Icc.mpr ⟨by omega, ?_⟩
    rw [← hac, sq]; exact Nat.mul_le_mul a2 c2
  rw [sum_mul_apply (f * g) h hfg hh (R := R) (fun x hx z hz => by
    obtain ⟨x1, x2⟩ := Finset.mem_Icc.mp hx
    obtain ⟨z1, z2⟩ := hS z hz
    refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
    calc x * z ≤ T ^ 2 * T := Nat.mul_le_mul x2 z2
      _ = T ^ 3 := by ring
      _ ≤ R := hR) F]
  have := sum_mul_apply f g hf hg (R := T ^ 2) (fun x hx y hy => by
    obtain ⟨x1, x2⟩ := hS x hx
    obtain ⟨y1, y2⟩ := hS y hy
    refine ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
    rw [sq]; exact Nat.mul_le_mul x2 y2) (fun d => ∑ z ∈ S, h z * F (d * z))
  simp_rw [mul_assoc, ← Finset.mul_sum] at this ⊢
  rw [this]

/-- `#{p' ∈ rest i : ∏ p' = m}`. -/
noncomputable def restCnt {k : ℕ} (b : Box k) (i : Fin k) (m : ℕ) : ℝ :=
  (((b.rest i).filter fun p' => ∏ j, p' j = m).card : ℝ)

theorem restCnt_nonneg {k : ℕ} (b : Box k) (i : Fin k) (m : ℕ) : 0 ≤ restCnt b i m := by
  unfold restCnt; positivity

theorem restCnt_le {k : ℕ} (b : Box k) (i : Fin k) (m : ℕ) :
    restCnt b i m ≤ (k.factorial : ℝ) := by
  unfold restCnt
  norm_cast
  set fib := (b.rest i).filter fun p' => ∏ j, p' j = m
  have hperm : ∀ p' ∈ fib, (List.ofFn p').Perm (1 :: m.primeFactorsList) := by
    intro p' hp'
    obtain ⟨hm, hq⟩ := Finset.mem_filter.mp hp'
    simp only [Box.rest, Fintype.mem_piFinset] at hm
    have hpr : ∀ j, j ≠ i → (p' j).Prime := fun j hj => by
      have := hm j
      rw [if_neg hj] at this
      exact (Finset.mem_filter.mp this).2
    have hi1 : p' i = 1 := by simpa using hm i
    set s : Multiset ℕ := Finset.univ.val.map p' with hs
    have hsl : s = (List.ofFn p' : Multiset ℕ) := Fin.univ_val_map p'
    have hc : s.count 1 = 1 := by
      rw [hs, Multiset.count_map]
      have : (Finset.univ.filter fun a => 1 = p' a) = {i} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h; by_contra hj; exact (hpr j hj).one_lt.ne h
        · rintro rfl; exact hi1.symm
      have h2 := congrArg Finset.card this
      rw [Finset.card_singleton] at h2
      exact (show (Finset.univ.val.filter fun a => 1 = p' a).card =
        (Finset.univ.filter fun a => 1 = p' a).card from rfl).trans h2
    have h1s : 1 ∈ s := Multiset.count_pos.mp (by omega)
    have hce : (s.erase 1).count 1 = 0 := by rw [Multiset.count_erase_self, hc]
    have hprod : (s.erase 1).toList.prod = m := by
      rw [Multiset.prod_toList, ← one_mul (s.erase 1).prod, ← Multiset.prod_cons,
        Multiset.cons_erase h1s, hs, ← Finset.prod_eq_multiset_prod, hq]
    have hprime : ∀ a ∈ (s.erase 1).toList, a.Prime := by
      intro a ha
      rw [Multiset.mem_toList] at ha
      have ha1 : a ≠ 1 := by
        rintro rfl; exact (Multiset.count_eq_zero.mp hce) ha
      obtain ⟨j, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_mem_erase ha)
      exact hpr j (by rintro rfl; exact ha1 hi1)
    have hu := Nat.primeFactorsList_unique hprod hprime
    have he : s.erase 1 = (m.primeFactorsList : Multiset ℕ) := by
      rw [← Multiset.coe_toList (s.erase 1)]; exact Multiset.coe_eq_coe.mpr hu
    rw [← Multiset.coe_eq_coe, ← hsl, ← Multiset.cons_coe, ← he, Multiset.cons_erase h1s]
  by_cases hne : fib.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hlen : (1 :: m.primeFactorsList).length = k := by
      rw [← (hperm p₀ hp₀).length_eq, List.length_ofFn]
    calc fib.card = (fib.image List.ofFn).card :=
          (Finset.card_image_of_injective _ List.ofFn_injective).symm
      _ ≤ (1 :: m.primeFactorsList).permutations.toFinset.card :=
          Finset.card_le_card fun xs hxs => by
            obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hxs
            exact List.mem_toFinset.mpr (List.mem_permutations.mpr (hperm p' hp'))
      _ ≤ (1 :: m.primeFactorsList).permutations.length := List.toFinset_card_le _
      _ = k.factorial := by rw [List.length_permutations, hlen]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

theorem restCnt_ne_zero {k : ℕ} {b : Box k} {i : Fin k} {m : ℕ} (h : restCnt b i m ≠ 0) :
    ∃ p' ∈ b.rest i, ∏ j, p' j = m := by
  unfold restCnt at h
  obtain ⟨p', hp'⟩ := Finset.card_ne_zero.mp (by exact_mod_cast h)
  exact ⟨p', (Finset.mem_filter.mp hp').1, (Finset.mem_filter.mp hp').2⟩

theorem sum_rest_eq {k : ℕ} (b : Box k) (i : Fin k) {S : Finset ℕ}
    (hS : ∀ p' ∈ b.rest i, ∏ j, p' j ∈ S) (g : ℕ → ℝ) :
    ∑ p' ∈ b.rest i, g (∏ j, p' j) = ∑ m ∈ S, restCnt b i m * g m := by
  rw [← Finset.sum_fiberwise_of_maps_to hS]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_congr rfl fun p' hp' => by rw [(Finset.mem_filter.mp hp').2], Finset.sum_const,
    nsmul_eq_mul, restCnt]

theorem Box.update_mem {k : ℕ} (b : Box k) (i : Fin k) {n : ℕ} (hn : n ∈ b.slot i)
    {p' : Fin k → ℕ} (hp' : p' ∈ b.rest i) :
    Function.update p' i n ∈ b.tuples ∧ ∏ j, Function.update p' i n j = n * ∏ j, p' j := by
  simp only [Box.rest, Fintype.mem_piFinset] at hp'
  constructor
  · simp only [Box.tuples, Fintype.mem_piFinset]
    intro j
    by_cases hj : j = i
    · subst hj; simpa [Box.slot] using hn
    · have := hp' j
      simp only [hj, if_false] at this
      simpa [Function.update_of_ne hj, Box.slot] using this
  · have h1 : p' i = 1 := by simpa using hp' i
    rw [Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), h1, one_mul]

theorem dy_eq (r : ℕ) : dy r = Ioc (2 ^ r / 2) (2 ^ r) := by
  unfold dy dyadic
  have h1 : ((2 : ℝ) ^ r / 2) = ((2 ^ r : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := by push_cast; ring
  have h2 : 2 * ((2 : ℝ) ^ r / 2) = ((2 ^ r : ℕ) : ℝ) := by push_cast; ring
  rw [h2, Nat.floor_natCast, h1, Nat.floor_div_natCast, Nat.floor_natCast]

theorem sum_Ioc_dyadic (L : ℕ) (φ : ℕ → ℝ) :
    ∑ q ∈ Ioc 0 (2 ^ L), φ q = ∑ r ∈ range (L + 1), ∑ q ∈ dy r, φ q := by
  induction L with
  | zero => simp [dy_eq]
  | succ L ih =>
    rw [Finset.sum_range_succ, ← ih, dy_eq,
      show 2 ^ (L + 1) / 2 = 2 ^ L by rw [pow_succ, Nat.mul_div_cancel _ (by norm_num)],
      Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.pow_le_pow_right (by norm_num) (by omega))]

theorem sum4_dyadic (L : ℕ) (W : ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ a ∈ Ioc 0 (2 ^ L), ∑ b ∈ Ioc 0 (2 ^ L), ∑ c ∈ Ioc 0 (2 ^ L), ∑ d ∈ Ioc 0 (2 ^ L),
        W a b c d =
      ∑ r₁ ∈ range (L + 1), ∑ r₂ ∈ range (L + 1), ∑ r₃ ∈ range (L + 1), ∑ r₄ ∈ range (L + 1),
        ∑ a ∈ dy r₁, ∑ b ∈ dy r₂, ∑ c ∈ dy r₃, ∑ d ∈ dy r₄, W a b c d := by
  simp_rw [sum_Ioc_dyadic L]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  simp_rw [Finset.sum_comm (s := dy r₂) (t := range (L + 1))]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₃ _ => ?_
  simp_rw [Finset.sum_comm (s := dy r₃) (t := range (L + 1)),
    Finset.sum_comm (s := dy r₂) (t := range (L + 1))]
  rw [Finset.sum_comm]

theorem kern_cast (N q x : ℕ) :
    ((kern N q x : ℝ) : ℂ) = ((if ((x : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD (q : ℤ)] then 1 else 0) -
      (if x.Coprime q then 1 else 0) / (q.totient : ℂ)) := by
  unfold kern; push_cast; split_ifs <;> simp

theorem slot_filter_eq {lo hi : ℕ} (hlo : 2 ≤ lo) (hhi : hi ≤ 2 * lo + 1) :
    (Ico lo hi).filter Nat.Prime =
      (dyadic ((lo : ℝ) - 1 / 2)).filter fun n => n.Prime ∧ lo ≤ n ∧ n < hi := by
  rw [dyadic_slot lo (by omega)]
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h1, h2⟩, hp⟩
    refine ⟨⟨by omega, ?_⟩, hp, h1, h2⟩
    by_contra hc
    have : n = 2 * lo := by omega
    subst this; exact (Nat.not_prime_mul (by omega) (by omega)) hp
  · rintro ⟨_, hp, h1, h2⟩; exact ⟨⟨h1, h2⟩, hp⟩

theorem lichtmanDelta_slot {lo hi : ℕ} (hlo : 2 ≤ lo) (hhi : hi ≤ 2 * lo + 1)
    (β : ℕ → ℂ) (M : ℝ) (a : ℤ) (q : ℕ) :
    lichtmanDelta (slotAlpha lo hi) β ((lo : ℝ) - 1 / 2) M a q =
      ∑ n ∈ (Ico lo hi).filter Nat.Prime, ∑ m ∈ dyadic M, β m *
        ((if ((n * m : ℕ) : ℤ) ≡ a [ZMOD (q : ℤ)] then 1 else 0) -
          (if (n * m).Coprime q then 1 else 0) / (q.totient : ℂ)) := by
  unfold lichtmanDelta
  rw [slot_filter_eq hlo hhi, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold slotAlpha
  split_ifs <;> simp

/-- One dyadic piece is `G³ K` times Lichtman's weighted sum. -/
theorem piece_eq_prop52Sum {lo hi : ℕ} (hlo : 2 ≤ lo) (hhi : hi ≤ 2 * lo + 1) (N : ℕ)
    (A B C cnt : ℕ → ℝ) {G K : ℝ} (hG : G ≠ 0) (hK : K ≠ 0) (Q₁ Q₂ Q₃ M : ℝ) :
    ((∑ q₁ ∈ dyadic Q₁, ∑ q₂ ∈ dyadic Q₂, ∑ q₃ ∈ dyadic Q₃, ∑ m ∈ dyadic M,
        A q₁ * B q₂ * C q₃ *
          (cnt m * ∑ n ∈ (Ico lo hi).filter Nat.Prime, kern N (q₁ * q₂ * q₃) (n * m)) : ℝ) : ℂ) =
      ((G ^ 3 * K : ℝ) : ℂ) *
        prop52Sum (slotAlpha lo hi) (fun m => ((cnt m / K : ℝ) : ℂ))
          (fun q => ((A q / G : ℝ) : ℂ)) (fun q => ((B q / G : ℝ) : ℂ))
          (fun q => ((C q / G : ℝ) : ℂ)) ((lo : ℝ) - 1 / 2) M Q₁ Q₂ Q₃ (N : ℤ) := by
  unfold prop52Sum
  simp_rw [lichtmanDelta_slot hlo hhi, ← kern_cast]
  push_cast
  have hG' : (G : ℂ) ≠ 0 := by exact_mod_cast hG
  have hK' : (K : ℂ) ≠ 0 := by exact_mod_cast hK
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q₃ _ => ?_
  rw [Finset.sum_comm (s := (Ico lo hi).filter Nat.Prime)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  field_simp

end Goldbach1745928.V7.Transfer
