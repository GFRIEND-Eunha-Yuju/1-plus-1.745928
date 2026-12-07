import Goldbach1745928.V7.Transfer.Cert

/-!
# V7 §3, lower half: combining a lower and an upper certified coefficient

`ρ⁻ = ρ₁ - ρ₂` where `ρ₁` is lower sieve data for `m₁` and `ρ₂` is upper sieve data
for `m₂`, when `markCount m = markCount m₁ - markCount m₂` pointwise and
`I⁻(m) = I⁻(m₁) - I⁺(m₂)`.  Certificates combine by concatenating the pieces
(with negated coefficients for `ρ₂`).
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

theorem meanDensity_eq_of_supp {Q Q' : ℕ} {ρ : ℕ → ℝ} (hQ : Q ≤ Q')
    (hs : ∀ d, ρ d ≠ 0 → 1 ≤ d ∧ d ≤ Q) : meanDensity Q' ρ = meanDensity Q ρ := by
  unfold meanDensity
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hQ) fun d hd hdQ => ?_
  by_contra hne
  have h0 : ρ d ≠ 0 := fun h => hne (by simp [h])
  exact hdQ (Finset.mem_Icc.mpr (hs d h0))

theorem divSum_sub (ρ σ : ℕ → ℝ) (n : ℕ) :
    divSum (fun d => ρ d - σ d) n = divSum ρ n - divSum σ n := by
  unfold divSum; exact Finset.sum_sub_distrib ..

theorem meanDensity_sub (Q : ℕ) (ρ σ : ℕ → ℝ) :
    meanDensity Q (fun d => ρ d - σ d) = meanDensity Q ρ - meanDensity Q σ := by
  unfold meanDensity; simp only [sub_div]; exact Finset.sum_sub_distrib ..

/-- Negate the coefficient of a piece. -/
def Piece.neg (P : Piece) : Piece := { P with coef := -P.coef }

theorem Piece.coeff_neg (N : ℕ) (P : Piece) (d : ℕ) : P.neg.coeff N d = -P.coeff N d := by
  simp [Piece.coeff, Piece.neg]

theorem Piece.Legal.mono {δ ε₀ ε₁ : ℝ} {N Q Q' : ℕ} {P : Piece} (h : P.Legal δ ε₀ N Q)
    (hε : ε₀ ≤ ε₁) (hQ : Q ≤ Q') : P.Legal δ ε₁ N Q' :=
  ⟨h.eps_pos, h.eps_le.trans hε, h.small_supp, h.small_bdd, h.factorable,
    fun d hd => (h.supp d hd).trans hQ, h.cell_coprime⟩

theorem Piece.Legal.neg {δ ε₀ : ℝ} {N Q : ℕ} {P : Piece} (h : P.Legal δ ε₀ N Q) :
    P.neg.Legal δ ε₀ N Q :=
  ⟨h.eps_pos, h.eps_le, h.small_supp, h.small_bdd, h.factorable,
    fun d hd => h.supp d (by rw [Piece.coeff_neg] at hd; exact fun h0 => hd (by rw [h0]; simp)), h.cell_coprime⟩

theorem list_sum_map_neg {α : Type*} (l : List α) (g : α → ℝ) :
    (l.map fun a => -g a).sum = -(l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem Certificate.M_nonneg {δ ε₀ M : ℝ} {k N Q : ℕ} {ρ : ℕ → ℝ}
    (h : Certificate δ ε₀ M k N Q ρ) : 0 ≤ M := by
  obtain ⟨_, _, _, hb, _⟩ := h.split
  exact (abs_nonneg _).trans (hb 0)

/-- Certificates are closed under subtraction. -/
theorem Certificate.sub {δ ε₁ ε₂ M₁ M₂ : ℝ} {k N Q₁ Q₂ : ℕ} {ρ₁ ρ₂ : ℕ → ℝ}
    (h₁ : Certificate δ ε₁ M₁ k N Q₁ ρ₁) (h₂ : Certificate δ ε₂ M₂ k N Q₂ ρ₂) :
    Certificate δ (max ε₁ ε₂) (M₁ + M₂) k N (max Q₁ Q₂) (fun d => ρ₁ d - ρ₂ d) := by
  have hM₁ := h₁.M_nonneg
  have hM₂ := h₂.M_nonneg
  obtain ⟨b₁, ps₁, he₁, hb₁, hs₁, hl₁, hp₁⟩ := h₁.split
  obtain ⟨b₂, ps₂, he₂, hb₂, hs₂, hl₂, hp₂⟩ := h₂.split
  refine ⟨?_, ⟨fun d => b₁ d - b₂ d, ps₁ ++ ps₂.map Piece.neg, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rcases le_total Q₁ Q₂ with h | h
    · rw [max_eq_right h]; exact h₂.level
    · rw [max_eq_left h]; exact h₁.level
  · intro d
    rw [he₁ d, he₂ d, List.map_append, List.sum_append, List.map_map]
    have : (ps₂.map ((fun P => P.coeff N d) ∘ Piece.neg)).sum = -(ps₂.map fun P => P.coeff N d).sum := by
      rw [← list_sum_map_neg]
      congr 1
      exact List.map_congr_left fun P _ => Piece.coeff_neg N P d
    rw [this]; ring
  · intro d
    exact (abs_sub _ _).trans (add_le_add (hb₁ d) (hb₂ d))
  · intro d hd
    by_cases h1 : b₁ d = 0
    · have h2 : b₂ d ≠ 0 := fun h2 => hd (by simp [h1, h2])
      obtain ⟨a, b, c, e, g⟩ := hs₂ d h2
      exact ⟨a, b, c.trans (le_max_right _ _), e, g⟩
    · obtain ⟨a, b, c, e, g⟩ := hs₁ d h1
      exact ⟨a, b, c.trans (le_max_left _ _), e, g⟩
  · simp only [List.length_append, List.length_map, Nat.cast_add]
    linarith
  · intro P hP
    rcases List.mem_append.mp hP with hP | hP
    · obtain ⟨a, b, c⟩ := hp₁ P hP
      exact ⟨by linarith, by linarith, c.mono (le_max_left _ _) (le_max_left _ _)⟩
    · obtain ⟨P', hP', rfl⟩ := List.mem_map.mp hP
      obtain ⟨a, b, c⟩ := hp₂ P' hP'
      refine ⟨by simpa [Piece.neg] using (show (P'.cells.length : ℝ) ≤ M₁ + M₂ by linarith), ?_,
        c.neg.mono (le_max_right _ _) (le_max_right _ _)⟩
      simp only [Piece.neg, abs_neg]; linarith
  · intro d hd
    by_cases h1 : ρ₁ d = 0
    · have h2 : ρ₂ d ≠ 0 := fun h2 => hd (by simp [h1, h2])
      obtain ⟨a, b⟩ := h₂.supp d h2
      exact ⟨a, b.trans (le_max_right _ _)⟩
    · obtain ⟨a, b⟩ := h₁.supp d h1
      exact ⟨a, b.trans (le_max_left _ _)⟩

/-- Combine lower data for `m₁` and upper data for `m₂` into lower data for `m`. -/
noncomputable def lowerData_combine {r r₂ : ℕ} {N : ℕ} {m m₁ : MarkedTerm r} {m₂ : MarkedTerm r₂}
    {F f : ℝ → ℝ} {η₁ η₂ η : ℝ}
    (S₁ : LowerSieveData N m₁ f η₁) (S₂ : UpperSieveData N m₂ F η₂)
    (hs₁ : ∀ d, S₁.ρ d ≠ 0 → 1 ≤ d ∧ d ≤ S₁.Q) (hs₂ : ∀ d, S₂.ρ d ≠ 0 → 1 ≤ d ∧ d ≤ S₂.Q)
    (hpt : ∀ n, 1 ≤ n → n ≤ N →
      markCount N m.D m.z n = markCount N m₁.D m₁.z n - markCount N m₂.D m₂.z n)
    (hden : markedDensity f m.D m.z m.T =
      markedDensity f m₁.D m₁.z m₁.T - markedDensity F m₂.D m₂.z m₂.T)
    (hη : η₁ + η₂ ≤ η) (hsf : 0 ≤ singularFactor N / Real.log N) :
    LowerSieveData N m f η where
  Q := max S₁.Q S₂.Q
  ρ := fun d => S₁.ρ d - S₂.ρ d
  pointwise n h1 h2 := by
    rw [divSum_sub, hpt n h1 h2]
    linarith [S₁.pointwise n h1 h2, S₂.pointwise n h1 h2]
  density := by
    rw [meanDensity_sub, meanDensity_eq_of_supp (le_max_left _ _) hs₁,
      meanDensity_eq_of_supp (le_max_right _ _) hs₂]
    have d1 := S₁.density
    have d2 := S₂.density
    set a := singularFactor N / Real.log N
    have e1 : ∀ x : ℝ, x * singularFactor N / Real.log N = x * a := fun x => by
      simp only [a]; ring
    rw [e1] at d1 d2 ⊢
    rw [hden]
    nlinarith


end Goldbach1745928.V7.Transfer
