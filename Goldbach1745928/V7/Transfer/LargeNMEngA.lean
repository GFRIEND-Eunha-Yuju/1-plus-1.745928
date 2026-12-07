import Goldbach1745928.V7.Transfer.LargeNMDefs

/-!
# V7 `lem:no-medium-slot`: helper lemmas for `eng_main` (sum manipulations)

* `sum_engF_mul`: unfolding `∑_{n<N} engF(n) g(n)` into rectangle sums.
* `sum_Ico_rtil_mul`: expanding `rtil` and reindexing `x = e·m`.
* `box_expand`: the two-variable version.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem sum_engF_mul {ι : Type*} (I : Finset ι) (v : ι → ℕ) (α : ι → ℝ)
    (A₁ B₁ A₂ B₂ : ι → ℕ) (w₁ w₂ ρ : ℕ → ℝ) (N : ℕ) (g : ℕ → ℝ)
    (hpos : ∀ σ ∈ I, ∀ x ∈ Ico (A₁ σ) (B₁ σ), ∀ y ∈ Ico (A₂ σ) (B₂ σ), v σ * x * y ≠ 0)
    (hlt : ∀ σ ∈ I, ∀ x ∈ Ico (A₁ σ) (B₁ σ), ∀ y ∈ Ico (A₂ σ) (B₂ σ), v σ * x * y < N) :
    ∑ n ∈ range N, engF I v α A₁ B₁ A₂ B₂ w₁ w₂ ρ n * g n =
      ∑ σ ∈ I, α σ * ∑ x ∈ Ico (A₁ σ) (B₁ σ), ∑ y ∈ Ico (A₂ σ) (B₂ σ),
        w₁ x * ρ x * (w₂ y * ρ y) * g (v σ * x * y) := by
  have h1 : ∀ n, engF I v α A₁ B₁ A₂ B₂ w₁ w₂ ρ n * g n = ∑ σ ∈ I, α σ *
      ∑ x ∈ Ico (A₁ σ) (B₁ σ), ∑ y ∈ Ico (A₂ σ) (B₂ σ),
        if v σ * x * y = n then w₁ x * ρ x * (w₂ y * ρ y) * g (v σ * x * y) else 0 := by
    intro n
    rw [engF_apply]
    split_ifs with hn
    · subst hn
      rw [zero_mul]; symm
      refine sum_eq_zero fun σ hσ => ?_
      rw [sum_eq_zero, mul_zero]
      intro x hx
      exact sum_eq_zero fun y hy => if_neg (hpos σ hσ x hx y hy)
    · rw [sum_mul]
      refine sum_congr rfl fun σ _ => ?_
      rw [mul_assoc, sum_mul]
      congr 1
      refine sum_congr rfl fun x _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun y _ => ?_
      split_ifs with h
      · rw [h]
      · rw [zero_mul]
  rw [sum_congr rfl fun n _ => h1 n, sum_comm]
  refine sum_congr rfl fun σ hσ => ?_
  rw [← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_ite_eq, if_pos (mem_range.2 (hlt σ hσ x hx y hy))]

theorem ceilDiv_le_iff {A e : ℕ} (he : 1 ≤ e) (m : ℕ) : (A + e - 1) / e ≤ m ↔ A ≤ e * m := by
  rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by omega), Nat.succ_mul, mul_comm e m]
  omega

theorem lt_ceilDiv_iff {B e : ℕ} (he : 1 ≤ e) (m : ℕ) : m < (B + e - 1) / e ↔ e * m < B := by
  rw [← not_le, ceilDiv_le_iff he, not_le]

theorem one_le_ceilDiv {A e : ℕ} (hA : 1 ≤ A) (he : 1 ≤ e) : 1 ≤ (A + e - 1) / e := by
  rw [Nat.le_div_iff_mul_le (by omega)]; omega

theorem sum_Ico_rtil_mul (z E : ℝ) {A : ℕ} (B : ℕ) (hA : 1 ≤ A) (φ : ℕ → ℝ) :
    ∑ x ∈ Ico A B, rtil z E x * φ x = ∑ e ∈ Ico 1 B, lamT z E e *
      ∑ i ∈ range ((B + e - 1) / e - (A + e - 1) / e), φ (e * ((A + e - 1) / e + i)) := by
  unfold rtil
  simp_rw [sum_mul]
  rw [sum_comm' (t' := Ico 1 B) (s' := fun e => (Ico A B).filter (e ∣ ·))]
  · refine sum_congr rfl fun e he => ?_
    have he1 : 1 ≤ e := (mem_Ico.1 he).1
    rw [← mul_sum, ← Finset.sum_Ico_eq_sum_range (fun m => φ (e * m))]
    congr 1
    refine Finset.sum_nbij' (fun x => x / e) (fun m => e * m) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_Ico] at hx
      obtain ⟨⟨h1, h2⟩, h3⟩ := hx
      simp only [mem_Ico]
      rw [ceilDiv_le_iff he1, lt_ceilDiv_iff he1, Nat.mul_div_cancel' h3]
      exact ⟨h1, h2⟩
    · intro m hm
      simp only [mem_Ico] at hm
      rw [ceilDiv_le_iff he1, lt_ceilDiv_iff he1] at hm
      simp only [mem_filter, mem_Ico]
      exact ⟨hm, dvd_mul_right e m⟩
    · intro x hx
      simp only [mem_filter] at hx
      exact Nat.mul_div_cancel' hx.2
    · intro m _
      exact Nat.mul_div_cancel_left m (by omega)
    · intro x hx
      simp only [mem_filter] at hx
      rw [Nat.mul_div_cancel' hx.2]
  · intro x e
    simp only [mem_Ico, Nat.mem_divisors, mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have := Nat.le_of_dvd (by omega) h3
      have := Nat.pos_of_dvd_of_pos h3 (by omega)
      exact ⟨⟨⟨h1, h2⟩, h3⟩, by omega, by omega⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, _, _⟩
      exact ⟨⟨h1, h2⟩, h3, by omega⟩

theorem box_expand (z E : ℝ) {A₁ A₂ : ℕ} (B₁ B₂ : ℕ) (hA₁ : 1 ≤ A₁) (hA₂ : 1 ≤ A₂)
    (w₁ w₂ : ℕ → ℝ) (G : ℕ → ℕ → ℝ) :
    ∑ x ∈ Ico A₁ B₁, ∑ y ∈ Ico A₂ B₂, w₁ x * rtil z E x * (w₂ y * rtil z E y) * G x y =
      ∑ e₁ ∈ Ico 1 B₁, ∑ e₂ ∈ Ico 1 B₂, lamT z E e₁ * lamT z E e₂ *
        ∑ i ∈ range ((B₁ + e₁ - 1) / e₁ - (A₁ + e₁ - 1) / e₁),
          ∑ j ∈ range ((B₂ + e₂ - 1) / e₂ - (A₂ + e₂ - 1) / e₂),
            w₁ (e₁ * ((A₁ + e₁ - 1) / e₁ + i)) * (w₂ (e₂ * ((A₂ + e₂ - 1) / e₂ + j)) *
              G (e₁ * ((A₁ + e₁ - 1) / e₁ + i)) (e₂ * ((A₂ + e₂ - 1) / e₂ + j))) := by
  have h0 : ∑ x ∈ Ico A₁ B₁, ∑ y ∈ Ico A₂ B₂, w₁ x * rtil z E x * (w₂ y * rtil z E y) * G x y =
      ∑ x ∈ Ico A₁ B₁, rtil z E x *
        ∑ y ∈ Ico A₂ B₂, rtil z E y * (w₁ x * (w₂ y * G x y)) := by
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by ring
  have h2 : ∀ x, ∑ y ∈ Ico A₂ B₂, rtil z E y * (w₁ x * (w₂ y * G x y)) =
      ∑ e₂ ∈ Ico 1 B₂, lamT z E e₂ * ∑ j ∈ range ((B₂ + e₂ - 1) / e₂ - (A₂ + e₂ - 1) / e₂),
        w₁ x * (w₂ (e₂ * ((A₂ + e₂ - 1) / e₂ + j)) * G x (e₂ * ((A₂ + e₂ - 1) / e₂ + j))) :=
    fun x => sum_Ico_rtil_mul z E B₂ hA₂ (fun y => w₁ x * (w₂ y * G x y))
  rw [h0]
  simp only [h2]
  rw [sum_Ico_rtil_mul z E B₁ hA₁]
  refine sum_congr rfl fun e₁ _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun e₂ _ => ?_
  rw [mul_assoc, ← mul_sum]

theorem box_side {A B e : ℕ} (hA : 1 ≤ A) (he : 1 ≤ e)
    (hL : 0 < (B + e - 1) / e - (A + e - 1) / e) :
    e * ((A + e - 1) / e + ((B + e - 1) / e - (A + e - 1) / e - 1)) ∈ Ico A B ∧
      e * ((A + e - 1) / e + ((B + e - 1) / e - (A + e - 1) / e)) ≤
        2 * (e * ((A + e - 1) / e + ((B + e - 1) / e - (A + e - 1) / e - 1))) := by
  have ha1 := one_le_ceilDiv hA he
  have cA := (ceilDiv_le_iff (A := A) he _).1 le_rfl
  have cB := (lt_ceilDiv_iff (B := B) he
    ((A + e - 1) / e + ((B + e - 1) / e - (A + e - 1) / e - 1))).1 (by omega)
  generalize (A + e - 1) / e = a at *
  generalize (B + e - 1) / e = b at *
  have hm : a ≤ a + (b - a - 1) := by omega
  have h1 : e * a ≤ e * (a + (b - a - 1)) := Nat.mul_le_mul_left e hm
  have h2 : e * 1 ≤ e * (a + (b - a - 1)) := Nat.mul_le_mul_left e (by omega)
  have h3 : a + (b - a) = a + (b - a - 1) + 1 := by omega
  refine ⟨mem_Ico.2 ⟨by omega, cB⟩, ?_⟩
  rw [h3, mul_add]
  omega

theorem lt_of_mul3_lt {v x y N : ℕ} (hv : 1 ≤ v) (hy : 1 ≤ y) (h : v * x * y < N) : x < N := by
  have : x ≤ v * x * y := by
    calc x = 1 * x * 1 := by ring
      _ ≤ v * x * y := Nat.mul_le_mul (Nat.mul_le_mul_right x hv) hy
  omega

end Goldbach1745928.V7.Transfer
