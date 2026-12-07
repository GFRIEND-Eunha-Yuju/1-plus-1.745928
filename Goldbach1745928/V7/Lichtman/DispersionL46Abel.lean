import Mathlib

/-!
# Lemma 4.6, step 3: two-dimensional discrete partial summation

`∑_o ∑_{s₀<s≤s₁} ∑_{0<h≤h₁} A_o(s,h) W_o(s,h)
   = ∑_{s',h'} ∑_o Δ²W̄_o(s',h') · ∑_{s≤s', h≤h'} A_o(s,h)`,
with `W̄` the extension by zero and `Δ²` the mixed forward difference. If every
partial sum, weighted by an arbitrary 1-bounded outer weight `g_o`, is `≤ B`, then the whole
sum is `≤ B · ∑_{s',h'} m(s',h')` for any majorant `m ≥ sup_o |Δ²W̄_o|`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset

noncomputable section

/-- Extension by zero outside `s ≤ s₁, h ≤ h₁`. -/
def wbar (w : ℕ → ℕ → ℂ) (s₁ h₁ s h : ℕ) : ℂ := if s ≤ s₁ ∧ h ≤ h₁ then w s h else 0

/-- Mixed forward difference of the zero extension. -/
def d2 (w : ℕ → ℕ → ℂ) (s₁ h₁ s h : ℕ) : ℂ :=
  wbar w s₁ h₁ s h - wbar w s₁ h₁ (s + 1) h - wbar w s₁ h₁ s (h + 1) +
    wbar w s₁ h₁ (s + 1) (h + 1)

theorem sum_Icc_telescope (g : ℕ → ℂ) {a b : ℕ} (hab : a ≤ b + 1) :
    ∑ i ∈ Icc a b, (g i - g (i + 1)) = g a - g (b + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, b + 1 = a + n := ⟨b + 1 - a, by omega⟩
  induction n generalizing b with
  | zero =>
    have : Icc a b = ∅ := by ext t; simp; omega
    rw [this, Finset.sum_empty, show b + 1 = a by omega, sub_self]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb
      have : a = 0 := by omega
      subst this
      simp
    · have hI : Icc a b = insert b (Icc a (b - 1)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : b ∉ Icc a (b - 1) := by
        simp only [Finset.mem_Icc, not_and, not_le]; omega
      rw [hI, Finset.sum_insert hnot, ih (b := b - 1) (by omega) (by omega),
        show b - 1 + 1 = b by omega]
      ring

theorem sum_comm4' {α β γ δ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ)
    (D : Finset δ) (F : α → β → γ → δ → ℂ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, F a b c d =
      ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, F a b c d := by
  calc _ = ∑ a ∈ A, ∑ c ∈ C, ∑ b ∈ B, ∑ d ∈ D, F a b c d :=
        Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ b ∈ B, ∑ d ∈ D, F a b c d := Finset.sum_comm
    _ = ∑ c ∈ C, ∑ a ∈ A, ∑ d ∈ D, ∑ b ∈ B, F a b c d :=
        Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm))
    _ = _ := Finset.sum_congr rfl (fun c _ => Finset.sum_comm)

theorem w_eq_sum_d2 (w : ℕ → ℕ → ℂ) {s₁ h₁ s h : ℕ} (hs : s ≤ s₁) (hh : h ≤ h₁) :
    w s h = ∑ s' ∈ Icc s s₁, ∑ h' ∈ Icc h h₁, d2 w s₁ h₁ s' h' := by
  have inner : ∀ s', ∑ h' ∈ Icc h h₁, d2 w s₁ h₁ s' h' =
      (wbar w s₁ h₁ s' h - wbar w s₁ h₁ s' (h₁ + 1)) -
        (wbar w s₁ h₁ (s' + 1) h - wbar w s₁ h₁ (s' + 1) (h₁ + 1)) := by
    intro s'
    have e : ∀ h', d2 w s₁ h₁ s' h' =
        (wbar w s₁ h₁ s' h' - wbar w s₁ h₁ s' (h' + 1)) -
          (wbar w s₁ h₁ (s' + 1) h' - wbar w s₁ h₁ (s' + 1) (h' + 1)) := by
      intro h'; unfold d2; ring
    rw [Finset.sum_congr rfl (fun h' _ => e h'), Finset.sum_sub_distrib,
      sum_Icc_telescope (fun j => wbar w s₁ h₁ s' j) (by omega),
      sum_Icc_telescope (fun j => wbar w s₁ h₁ (s' + 1) j) (by omega)]
  rw [Finset.sum_congr rfl (fun s' _ => inner s'),
    sum_Icc_telescope (fun i => wbar w s₁ h₁ i h - wbar w s₁ h₁ i (h₁ + 1)) (by omega)]
  simp [wbar, hs, hh]

/-- **Two-dimensional Abel summation with outer weights.** -/
theorem abel2_bound {ι : Type*} (O : Finset ι) (s₀ s₁ h₁ : ℕ) (A W : ι → ℕ → ℕ → ℂ)
    (m : ℕ → ℕ → ℝ) (B : ℝ) (hm0 : ∀ s h, 0 ≤ m s h)
    (hm : ∀ o ∈ O, ∀ s ∈ Ioc s₀ s₁, ∀ h ∈ Ioc 0 h₁, ‖d2 (W o) s₁ h₁ s h‖ ≤ m s h)
    (hB : ∀ g : ι → ℂ, (∀ o, ‖g o‖ ≤ 1) → ∀ s' ∈ Ioc s₀ s₁, ∀ h' ∈ Ioc 0 h₁,
      ‖∑ o ∈ O, g o * ∑ s ∈ Ioc s₀ s', ∑ h ∈ Ioc 0 h', A o s h‖ ≤ B) :
    ‖∑ o ∈ O, ∑ s ∈ Ioc s₀ s₁, ∑ h ∈ Ioc 0 h₁, A o s h * W o s h‖ ≤
      B * ∑ s ∈ Ioc s₀ s₁, ∑ h ∈ Ioc 0 h₁, m s h := by
  -- rewrite each `W` via `d2`, then swap
  have step : ∀ o ∈ O, ∑ s ∈ Ioc s₀ s₁, ∑ h ∈ Ioc 0 h₁, A o s h * W o s h =
      ∑ s' ∈ Ioc s₀ s₁, ∑ h' ∈ Ioc 0 h₁, d2 (W o) s₁ h₁ s' h' *
        ∑ s ∈ Ioc s₀ s', ∑ h ∈ Ioc 0 h', A o s h := by
    intro o _
    have e1 : ∀ s ∈ Ioc s₀ s₁, ∀ h ∈ Ioc 0 h₁, A o s h * W o s h =
        ∑ s' ∈ Ioc s₀ s₁, ∑ h' ∈ Ioc 0 h₁,
          (if s ≤ s' ∧ h ≤ h' then A o s h * d2 (W o) s₁ h₁ s' h' else 0) := by
      intro s hs h hh
      rw [Finset.mem_Ioc] at hs hh
      rw [w_eq_sum_d2 (W o) hs.2 hh.2, Finset.mul_sum]
      have hI : Icc s s₁ = (Ioc s₀ s₁).filter (fun s' => s ≤ s') := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc]; omega
      rw [hI, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun s' _ => ?_)
      have hJ : Icc h h₁ = (Ioc 0 h₁).filter (fun h' => h ≤ h') := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_Ioc]; omega
      split_ifs with hss
      · rw [hJ, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun h' _ => ?_)
        by_cases hh' : h ≤ h' <;> simp [hss, hh']
      · symm; refine Finset.sum_eq_zero (fun h' _ => ?_); simp [hss]
    rw [Finset.sum_congr rfl (fun s hs => Finset.sum_congr rfl (fun h hh => e1 s hs h hh))]
    rw [sum_comm4']
    refine Finset.sum_congr rfl (fun s' hs' => ?_)
    refine Finset.sum_congr rfl (fun h' hh' => ?_)
    rw [Finset.mul_sum]
    rw [Finset.mem_Ioc] at hs' hh'
    have hI : Ioc s₀ s' = (Ioc s₀ s₁).filter (fun s => s ≤ s') := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
    have hJ : Ioc 0 h' = (Ioc 0 h₁).filter (fun h => h ≤ h') := by
      ext t; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
    rw [hI, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [hJ, Finset.sum_filter]
    split_ifs with hs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun h _ => ?_)
      by_cases hh : h ≤ h' <;> simp [hs, hh, mul_comm]
    · refine Finset.sum_eq_zero (fun h _ => ?_); simp [hs]
  rw [Finset.sum_congr rfl step, Finset.sum_comm]
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun s' hs' => ?_))
  rw [Finset.sum_comm, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun h' hh' => ?_))
  set P := fun o => ∑ s ∈ Ioc s₀ s', ∑ h ∈ Ioc 0 h', A o s h
  change ‖∑ o ∈ O, d2 (W o) s₁ h₁ s' h' * P o‖ ≤ B * m s' h'
  rcases (hm0 s' h').lt_or_eq with hpos | hzero
  · classical
    set g : ι → ℂ := fun o => if o ∈ O then d2 (W o) s₁ h₁ s' h' / (m s' h' : ℂ) else 0
    have hg : ∀ o, ‖g o‖ ≤ 1 := by
      intro o
      simp only [g]
      split_ifs with ho
      · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
          div_le_one hpos]
        exact hm o ho s' hs' h' hh'
      · simp
    have e : ∑ o ∈ O, d2 (W o) s₁ h₁ s' h' * P o = (m s' h' : ℂ) * ∑ o ∈ O, g o * P o := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun o ho => ?_)
      simp only [g, if_pos ho]
      have : (m s' h' : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, mul_comm]
    exact mul_le_mul_of_nonneg_right (hB g hg s' hs' h' hh') hpos.le
  · have : ∀ o ∈ O, d2 (W o) s₁ h₁ s' h' = 0 := by
      intro o ho
      have := hm o ho s' hs' h' hh'
      rw [← hzero] at this
      exact norm_le_zero_iff.mp this
    rw [Finset.sum_eq_zero (fun o ho => by rw [this o ho, zero_mul]), ← hzero]
    simp

end

end Goldbach1745928.V7.Lichtman
