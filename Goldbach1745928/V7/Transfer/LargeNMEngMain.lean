import Goldbach1745928.V7.Transfer.LargeNMRect
import Goldbach1745928.V7.Transfer.LargeNMRough
import Goldbach1745928.V7.Transfer.LargeNMEngA
import Goldbach1745928.V7.Transfer.LargeNMEngB

/-!
# V7 `lem:no-medium-slot`: the main term of a rectangle combination

After the truncated roughness expansion `rtil`, each rectangle splits into
`≤ E²` rectangles `u·[A,A+L)·[B,B+M)`, bounded by `rect_kern_bound`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem eng_main {ε : ℝ} (hε : 0 < ε) : ∃ C > 0, ∀ (N Q : ℕ) (c : ℕ → ℝ) (Cc : ℝ), 1 ≤ Q →
    (∀ d, |c d| ≤ Cc) → (∀ d, c d ≠ 0 → d.Coprime N) →
    ∀ (ι : Type) (I : Finset ι) (v : ι → ℕ) (α : ι → ℝ) (A₁ B₁ A₂ B₂ : ι → ℕ)
      (k₁ k₂ : SlotKind), k₁ ≠ .mob → k₂ ≠ .mob →
      (∀ σ ∈ I, 1 ≤ v σ ∧ 1 ≤ A₁ σ ∧ 1 ≤ A₂ σ) →
      (∀ σ ∈ I, ∀ x ∈ Ico (A₁ σ) (B₁ σ), ∀ y ∈ Ico (A₂ σ) (B₂ σ), v σ * x * y < N) →
      ∀ (z E : ℝ), 0 ≤ E →
      |wErr N Q c (engF I v α A₁ B₁ A₂ B₂ k₁.raw k₂.raw (rtil z E))| ≤
        (∑ σ ∈ I, |α σ|) *
          (E ^ 2 * (C * Cc * (Q : ℝ) ^ (3 / 2 + ε) * (1 + Real.log (2 * N)) ^ 2)) := by
  obtain ⟨C, hC, hrect⟩ := rect_kern_bound hε
  refine ⟨C, hC, ?_⟩
  intro N Q c Cc hQ hc hcop ι I v α A₁ B₁ A₂ B₂ k₁ k₂ hk₁ hk₂ hge hlt z E hE
  have hCc : 0 ≤ Cc := (abs_nonneg _).trans (hc 0)
  have hK : 0 ≤ C * Cc * (Q : ℝ) ^ (3 / 2 + ε) := by positivity
  have hX : 0 ≤ (1 + Real.log (2 * N)) ^ 2 := sq_nonneg _
  have hpos : ∀ σ ∈ I, ∀ x ∈ Ico (A₁ σ) (B₁ σ), ∀ y ∈ Ico (A₂ σ) (B₂ σ), v σ * x * y ≠ 0 := by
    intro σ hσ x hx y hy
    obtain ⟨h1, h2, h3⟩ := hge σ hσ
    have := (mem_Ico.1 hx).1; have := (mem_Ico.1 hy).1
    exact mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
  have hexp : wErr N Q c (engF I v α A₁ B₁ A₂ B₂ k₁.raw k₂.raw (rtil z E)) =
      ∑ σ ∈ I, α σ * ∑ e₁ ∈ Ico 1 (B₁ σ), ∑ e₂ ∈ Ico 1 (B₂ σ), lamT z E e₁ * lamT z E e₂ *
        ∑ d ∈ Icc 1 Q, c d *
          ∑ i ∈ range ((B₁ σ + e₁ - 1) / e₁ - (A₁ σ + e₁ - 1) / e₁),
            ∑ j ∈ range ((B₂ σ + e₂ - 1) / e₂ - (A₂ σ + e₂ - 1) / e₂),
              k₁.raw (e₁ * ((A₁ σ + e₁ - 1) / e₁ + i)) *
                (k₂.raw (e₂ * ((A₂ σ + e₂ - 1) / e₂ + j)) *
                  kern N d (v σ * e₁ * e₂ * ((A₁ σ + e₁ - 1) / e₁ + i) *
                    ((A₂ σ + e₂ - 1) / e₂ + j))) := by
    unfold wErr
    simp only [sum_engF_mul I v α A₁ B₁ A₂ B₂ k₁.raw k₂.raw (rtil z E) N _ hpos hlt]
    have hb : ∀ d, ∀ σ ∈ I, ∑ x ∈ Ico (A₁ σ) (B₁ σ), ∑ y ∈ Ico (A₂ σ) (B₂ σ),
        k₁.raw x * rtil z E x * (k₂.raw y * rtil z E y) * kern N d (v σ * x * y) =
        ∑ e₁ ∈ Ico 1 (B₁ σ), ∑ e₂ ∈ Ico 1 (B₂ σ), lamT z E e₁ * lamT z E e₂ *
          ∑ i ∈ range ((B₁ σ + e₁ - 1) / e₁ - (A₁ σ + e₁ - 1) / e₁),
            ∑ j ∈ range ((B₂ σ + e₂ - 1) / e₂ - (A₂ σ + e₂ - 1) / e₂),
              k₁.raw (e₁ * ((A₁ σ + e₁ - 1) / e₁ + i)) *
                (k₂.raw (e₂ * ((A₂ σ + e₂ - 1) / e₂ + j)) *
                  kern N d (v σ * e₁ * e₂ * ((A₁ σ + e₁ - 1) / e₁ + i) *
                    ((A₂ σ + e₂ - 1) / e₂ + j))) := by
      intro d σ hσ
      rw [box_expand z E (B₁ σ) (B₂ σ) (hge σ hσ).2.1 (hge σ hσ).2.2 k₁.raw k₂.raw
        (fun x y => kern N d (v σ * x * y))]
      refine sum_congr rfl fun e₁ _ => sum_congr rfl fun e₂ _ => ?_
      congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      congr 3
      ring
    rw [sum_congr rfl fun d _ => by rw [sum_congr rfl fun σ hσ => by rw [hb d σ hσ]]]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun e₂ _ => ?_
    refine sum_congr rfl fun d _ => ?_
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  rw [hexp, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ hσ => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine abs_lamT_double_le z hE _ _ _ (mul_nonneg hK hX) _ fun e₁ h₁ e₂ h₂ => ?_
  obtain ⟨hv, hA₁, hA₂⟩ := hge σ hσ
  have he₁ := (mem_Ico.1 h₁).1
  have he₂ := (mem_Ico.1 h₂).1
  refine eng_term N Q c _ hK hk₁ hk₂ (v σ * e₁ * e₂) _ _ e₁ e₂ _ _ he₁ he₂
    (one_le_ceilDiv hA₁ he₁) (one_le_ceilDiv hA₂ he₂)
    (fun w w' hw hw' hw0 hw0' => hrect N Q c Cc hQ hc hcop _ _ _ _ _ w w'
      (Nat.one_le_iff_ne_zero.2 (mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)))
      hw hw' hw0 hw0') ?_
  intro hL₁ hL₂
  obtain ⟨hx, hx2⟩ := box_side hA₁ he₁ hL₁
  obtain ⟨hy, hy2⟩ := box_side hA₂ he₂ hL₂
  have hxy := hlt σ hσ _ hx _ hy
  have hxN := lt_of_mul3_lt hv (by have := (mem_Ico.1 hy).1; omega) hxy
  have hxy' := hxy
  rw [mul_right_comm] at hxy'
  have hyN := lt_of_mul3_lt hv (by have := (mem_Ico.1 hx).1; omega) hxy'
  omega


end Goldbach1745928.V7.Transfer
