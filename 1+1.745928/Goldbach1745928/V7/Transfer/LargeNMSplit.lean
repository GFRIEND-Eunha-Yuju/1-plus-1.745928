import Goldbach1745928.V7.Transfer.LargeNMClass
import Goldbach1745928.V7.Transfer.LargeNMNum

/-!
# V7 `lem:no-medium-slot`: splitting a factor list into short and long factors
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem prodFac_nil' (z : ℝ) (Y : ℕ) : prodFac z Y [] = 1 := by simp [prodFac]

theorem prodFac_single (z : ℝ) (Y : ℕ) (f : SlotKind × ℕ) : prodFac z Y [f] = facAF z Y f := by
  simp [prodFac]

theorem prodFac_pair (z : ℝ) (Y : ℕ) (f g : SlotKind × ℕ) :
    prodFac z Y [f, g] = facAF z Y f * facAF z Y g := by
  simp [prodFac]

theorem wErr_Q_zero (N : ℕ) (c : ℕ → ℝ) (f : ArithmeticFunction ℝ) : wErr N 0 c f = 0 := by
  simp [wErr]

theorem nm_zero_bound (N Q : ℕ) (c : ℕ → ℝ) (A : ℝ) :
    |wErr N Q c 0| ≤ (N : ℝ) / Real.log N ^ A := by
  have : wErr N Q c 0 = 0 := by simp [wErr]
  rw [this, abs_zero]
  exact div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Real.log_natCast_nonneg N) A)

theorem cutAF_eq_zero {lo t : ℕ} {F : ArithmeticFunction ℝ}
    (h : ∀ n, lo ≤ n → n < t → F n ≠ 0 → False) : cutAF lo t F = 0 := by
  ext n
  rw [cutAF_apply, ArithmeticFunction.zero_apply]
  split_ifs with hn
  · by_contra h'; exact h n hn.1 hn.2 h'
  · rfl

theorem cutAF_ne_zero {lo t n : ℕ} {F : ArithmeticFunction ℝ} (h : cutAF lo t F n ≠ 0) :
    lo ≤ n ∧ n < t ∧ F n ≠ 0 := by
  rw [cutAF_apply] at h
  split_ifs at h with hn
  · exact ⟨hn.1, hn.2, h⟩
  · exact absurd rfl h

theorem cutAF_of_ge {lo t : ℕ} (F : ArithmeticFunction ℝ) (h : t ≤ lo) : cutAF lo t F = 0 :=
  cutAF_eq_zero fun _ h1 h2 _ => by omega

theorem cutAF_zero' (lo t : ℕ) : cutAF lo t 0 = 0 :=
  cutAF_eq_zero fun _ _ _ h => h rfl

theorem mul_ne_zero_supp {f g : ArithmeticFunction ℝ} {n : ℕ} (h : (f * g) n ≠ 0) :
    ∃ a b, a * b = n ∧ f a ≠ 0 ∧ g b ≠ 0 := by
  rw [ArithmeticFunction.mul_apply] at h
  obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a, b, (Nat.mem_divisorsAntidiagonal.1 hab).1, left_ne_zero_of_mul hne,
    right_ne_zero_of_mul hne⟩

theorem prod_pow_le_len {l : List (SlotKind × ℕ)} {X : ℝ} (hX : 1 ≤ X)
    (hl : ∀ f ∈ l, (2 : ℝ) ^ f.2 ≤ X) : (l.map fun f => (2 : ℝ) ^ f.2).prod ≤ X ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    have h0 : (0 : ℝ) ≤ (t.map fun f => (2 : ℝ) ^ f.2).prod :=
      List.prod_nonneg fun x hx => by obtain ⟨f, -, rfl⟩ := List.mem_map.1 hx; positivity
    exact mul_le_mul (hl a (by simp)) (ih fun f hf => hl f (by simp [hf])) h0 (by linarith)

theorem pow_len_le_prod {l : List (SlotKind × ℕ)} {M : ℝ} (hM : 1 ≤ M)
    (hl : ∀ f ∈ l, M ≤ (2 : ℝ) ^ f.2 / 2) : M ^ l.length ≤ (l.map fun f => (2 : ℝ) ^ f.2 / 2).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact mul_le_mul (hl a (by simp)) (ih fun f hf => hl f (by simp [hf])) (by positivity)
      (by linarith [hl a (by simp)])

/-- With no long factor, the support of the product lies below `X ^ 6`. -/
theorem nm_cut_nil {z : ℝ} {Y : ℕ} {sh : List (SlotKind × ℕ)} {X : ℝ} {lo t : ℕ} (hX : 1 ≤ X)
    (hsh : ∀ f ∈ sh, (2 : ℝ) ^ f.2 ≤ X) (h6 : sh.length ≤ 6) (hlo : X ^ 6 < lo) :
    cutAF lo t (prodFac z Y sh * prodFac z Y []) = 0 := by
  refine cutAF_eq_zero fun n hn _ h => ?_
  rw [prodFac_nil', mul_one] at h
  have h1 := (prodFac_supp sh h).2.trans
    ((prod_pow_le_len hX hsh).trans (pow_le_pow_right₀ hX h6))
  have h2 : (lo : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- A nonzero value of `sh * lg` is at least `M ^ k` when `lg` has `≥ k` factors `≥ M`. -/
theorem nm_slot_ge {z : ℝ} {Y : ℕ} {sh lg : List (SlotKind × ℕ)} {M : ℝ} (hM : 1 ≤ M)
    (hl : ∀ f ∈ lg, M ≤ (2 : ℝ) ^ f.2 / 2) {k : ℕ} (hk : k ≤ lg.length) {n : ℕ}
    (h : (prodFac z Y sh * prodFac z Y lg) n ≠ 0) : M ^ k ≤ n := by
  obtain ⟨a, b, rfl, ha, hb⟩ := mul_ne_zero_supp h
  have ha0 : a ≠ 0 := fun h0 => ha (by rw [h0, ArithmeticFunction.map_zero])
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ha0
  have hb' := (pow_le_pow_right₀ hM hk).trans ((pow_len_le_prod hM hl).trans (prodFac_supp lg hb).1)
  push_cast
  exact hb'.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h1)

theorem hbY_lt {N lo : ℕ} {M x : ℝ} (hlo : lo < N) (h : (2 * (N : ℝ)) ^ (1 / 3 : ℝ) < M)
    (hx : M ≤ x) : (hbY lo : ℝ) < x := by
  unfold hbY
  refine lt_of_le_of_lt (Nat.floor_le (by positivity)) ?_
  refine lt_of_le_of_lt (Real.rpow_le_rpow (by positivity) ?_ (by norm_num)) (h.trans_le hx)
  have : 2 * lo + 1 ≤ 2 * N := by omega
  exact_mod_cast this

/-- Splitting a list without medium factors into short and long factors. -/
theorem nm_split {N : ℕ} {δ : ℝ} (z : ℝ) (Y : ℕ) (l : List (SlotKind × ℕ))
    (hl : ∀ f ∈ l, ¬ IsMed N δ f) (h6 : l.length ≤ 6) :
    ∃ sh lg : List (SlotKind × ℕ), prodFac z Y l = prodFac z Y sh * prodFac z Y lg ∧
      sh.length ≤ 6 ∧ lg.length ≤ 6 ∧ (∀ f ∈ sh, (2 : ℝ) ^ f.2 ≤ 2 * (N : ℝ) ^ (3 * δ)) ∧
      (∀ f ∈ lg, (N : ℝ) ^ (1 / 3 + δ / 4) < (2 : ℝ) ^ f.2) := by
  let p : SlotKind × ℕ → Bool := fun f => decide ((2 : ℝ) ^ f.2 / 2 < (N : ℝ) ^ (3 * δ))
  refine ⟨l.filter p, l.filter (fun f => !p f), ?_, (List.length_filter_le _ _).trans h6,
    (List.length_filter_le _ _).trans h6, fun f hf => ?_, fun f hf => ?_⟩
  · rw [← prodFac_append]; exact prodFac_perm z Y (List.filter_append_perm p l).symm
  · have := (List.mem_filter.1 hf).2
    simp only [p, decide_eq_true_eq] at this
    linarith
  · obtain ⟨hfl, hp⟩ := List.mem_filter.1 hf
    simp only [p, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hp
    have := hl f hfl
    unfold IsMed at this
    push Not at this
    exact this hp

/-- Long Möbius factors vanish. -/
theorem nm_mob_zero {N lo : ℕ} {δ z : ℝ} {r : ℕ} (hlo : lo < N)
    (hcube : (2 * (N : ℝ)) ^ (1 / 3 : ℝ) < (N : ℝ) ^ (1 / 3 + δ / 4) / 2)
    (hr : (N : ℝ) ^ (1 / 3 + δ / 4) < (2 : ℝ) ^ r) : facAF z (hbY lo) (.mob, r) = 0 :=
  facAF_mob_eq_zero (hbY_lt hlo hcube (by linarith))

/-- Two slots whose supports are too large for `(t₁ - 1) (t₂ - 1) < N`. -/
theorem nm_rank2_zero {G₁ G₂ : ArithmeticFunction ℝ} {K P : ℝ} {N t₁ t₂ : ℕ}
    (h₁ : ∀ n, G₁ n ≠ 0 → K ≤ (n : ℝ) ∧ n < t₁) (h₂ : ∀ n, G₂ n ≠ 0 → P < (n : ℝ) ∧ n < t₂)
    (hP : 0 ≤ P) (hKP : (N : ℝ) ≤ K * P) (ht : (t₁ - 1) * (t₂ - 1) < N) : G₁ * G₂ = 0 := by
  ext n
  rw [ArithmeticFunction.zero_apply]
  by_contra h
  obtain ⟨a, b, -, ha, hb⟩ := mul_ne_zero_supp h
  obtain ⟨ha1, ha2⟩ := h₁ a ha
  obtain ⟨hb1, hb2⟩ := h₂ b hb
  have hab : a * b < N := lt_of_le_of_lt (Nat.mul_le_mul (by omega) (by omega)) ht
  have hab' : (a : ℝ) * b < N := by exact_mod_cast hab
  have : K * P ≤ (a : ℝ) * b :=
    (mul_le_mul_of_nonneg_right ha1 hP).trans (mul_le_mul_of_nonneg_left hb1.le (Nat.cast_nonneg _))
  linarith

/-- A slot with at least two long factors kills the rank-two product. -/
theorem nm_cut_two_zero {z : ℝ} {Y : ℕ} {sh lg : List (SlotKind × ℕ)} {M P : ℝ}
    {N lo₁ t₁ t₂ : ℕ} {G : ArithmeticFunction ℝ} (hM : 1 ≤ M)
    (hlg : ∀ f ∈ lg, M ≤ (2 : ℝ) ^ f.2 / 2) (h2 : 2 ≤ lg.length) (hP : 0 ≤ P)
    (hMP : (N : ℝ) ≤ M ^ 2 * P) (hG : ∀ n, G n ≠ 0 → P < (n : ℝ) ∧ n < t₂)
    (ht : (t₁ - 1) * (t₂ - 1) < N) :
    cutAF lo₁ t₁ (prodFac z Y sh * prodFac z Y lg) * G = 0 :=
  nm_rank2_zero (fun n hn => by
    obtain ⟨-, hn2, hn3⟩ := cutAF_ne_zero hn
    exact ⟨nm_slot_ge hM hlg h2 hn3, hn2⟩) hG hP hMP ht

end Goldbach1745928.V7.Transfer
