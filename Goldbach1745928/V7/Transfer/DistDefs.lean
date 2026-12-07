import Goldbach1745928.V7.Transfer.Cert

/-! # V7 §3.6–§3.9: the signed box discrepancy and its linearity -/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-- The signed box discrepancy `S_ρ(𝓑) - X ∑_{d ≤ Q} ρ(d)/φ(d)`. -/
noncomputable def disc {k : ℕ} (N Q : ℕ) (b : Box k) (ρ : ℕ → ℝ) : ℝ :=
  boxSieveSum N b ρ - b.card * meanDensity Q ρ

theorem disc_add {k : ℕ} (N Q : ℕ) (b : Box k) (ρ σ : ℕ → ℝ) :
    disc N Q b (fun d => ρ d + σ d) = disc N Q b ρ + disc N Q b σ := by
  unfold disc boxSieveSum meanDensity divSum
  simp only [Finset.sum_add_distrib, add_div]
  ring

theorem disc_zero {k : ℕ} (N Q : ℕ) (b : Box k) : disc N Q b (fun _ => 0) = 0 := by
  simp [disc, boxSieveSum, meanDensity, divSum]

theorem disc_listSum {k : ℕ} (N Q : ℕ) (b : Box k) {α : Type*} (ps : List α)
    (c : α → ℕ → ℝ) :
    disc N Q b (fun d => (ps.map fun P => c P d).sum) = (ps.map fun P => disc N Q b (c P)).sum := by
  induction ps with
  | nil => simpa using disc_zero N Q b
  | cons P ps ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [disc_add, ih]

theorem disc_congr {k : ℕ} (N Q : ℕ) (b : Box k) {ρ σ : ℕ → ℝ} (h : ∀ d, ρ d = σ d) :
    disc N Q b ρ = disc N Q b σ := by
  rw [show ρ = σ from funext h]

theorem list_abs_sum_le {α : Type*} (l : List α) (f : α → ℝ) :
    |(l.map f).sum| ≤ (l.map fun a => |f a|).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

theorem list_sum_comm {α β : Type*} (l : List α) (m : List β) (f : α → β → ℝ) :
    (l.map fun a => (m.map fun b => f a b).sum).sum =
      (m.map fun b => (l.map fun a => f a b).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [← list_sum_map_add]

theorem list_sum_le_card_mul {α : Type*} (l : List α) (f : α → ℝ) {c : ℝ}
    (h : ∀ a ∈ l, f a ≤ c) : (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := ih fun b hb => h b (by simp [hb])
    have := h a (by simp)
    push_cast; linarith

end Goldbach1745928.V7.Transfer
