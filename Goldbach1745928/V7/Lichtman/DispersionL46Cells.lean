import Goldbach1745928.V7.Lichtman.DispersionL46Decomp
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCoprimePartitionCost

/-!
# Lemma 4.6, step 6: Fouvry's splitting into cross-coprime cells

If every pair `(n₁r₂s₂, n₂)` in the support of `E₃` is admissible (`admissiblePairs T ω`:
coprime, `≤ T`, at most `ω` prime factors each), then
`E₃ = ∑_κ E₃|_{cell κ}` over the colour classes `κ` of goldbach-lean's matrix colouring
(Fouvry 1987, Lemme 6/7), and every cell is cross-coprime.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real
open LiLiuPrereqFouvry.CoprimePartition

noncomputable section

open scoped Classical

theorem cell_crossCoprime (T ω : ℕ) (κ : MatrixColor T ω) :
    CrossCoprime (↑(cell T ω κ) : Set (ℕ × ℕ)) := by
  intro p hp p' hp'
  exact ⟨cell_cross_coprime hp hp', cell_cross_coprime hp' hp⟩

theorem sum_comm8 {κ α₁ α₂ α₃ α₄ α₅ α₆ α₇ : Type*} (K : Finset κ) (A₁ : Finset α₁)
    (A₂ : Finset α₂) (A₃ : Finset α₃) (A₄ : Finset α₄) (A₅ : Finset α₅) (A₆ : Finset α₆)
    (A₇ : Finset α₇) (F : κ → α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → ℂ) :
    ∑ k ∈ K, ∑ a ∈ A₁, ∑ b ∈ A₂, ∑ c ∈ A₃, ∑ d ∈ A₄, ∑ e ∈ A₅, ∑ f ∈ A₆, ∑ g ∈ A₇,
        F k a b c d e f g =
      ∑ a ∈ A₁, ∑ b ∈ A₂, ∑ c ∈ A₃, ∑ d ∈ A₄, ∑ e ∈ A₅, ∑ f ∈ A₆, ∑ g ∈ A₇, ∑ k ∈ K,
        F k a b c d e f g := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun f _ => ?_)
  rw [Finset.sum_comm]

/-- Summing the cell indicator over all colours of admissible pairs. -/
theorem sum_cells_ite {T ω : ℕ} {p : ℕ × ℕ} (hp : p ∈ admissiblePairs T ω) (P : Prop)
    [Decidable P] (Y : ℂ) :
    ∑ k ∈ (admissiblePairs T ω).image (matrixColor T ω),
        (if P ∧ p ∈ (↑(cell T ω k) : Set (ℕ × ℕ)) then Y else 0) = if P then Y else 0 := by
  have : ∀ k, (P ∧ p ∈ (↑(cell T ω k) : Set (ℕ × ℕ))) ↔ (P ∧ matrixColor T ω p = k) := by
    intro k
    rw [Finset.mem_coe, mem_cell]
    tauto
  simp_rw [this]
  by_cases hP : P
  · simp only [hP, true_and]
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.mem_image_of_mem _ hp)]
    simp
  · simp [hP]

theorem sum_cells_ite' {T ω : ℕ} {p : ℕ × ℕ} (hp : p ∈ admissiblePairs T ω) (Y : ℂ) :
    ∑ k ∈ (admissiblePairs T ω).image (matrixColor T ω),
        (if p ∈ (↑(cell T ω k) : Set (ℕ × ℕ)) then Y else 0) = Y := by
  have := sum_cells_ite hp True Y
  simpa using this

/-- **`E₃` as a sum over Fouvry cells.** -/
theorem dispE3_eq_sum_cells (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (e f : ℕ)
    (N M Q S R H Cl x : ℝ) (T ω : ℕ)
    (hP : ∀ q s₁ r₁ s₂ r₂ n₁ n₂ : ℕ, s₂ ∈ dyadic S → r₂ ∈ dyadic R → n₁ ∈ dyadic N →
      n₂ ∈ dyadic N →
      c e s₁ * c' f r₁ * c e s₂ * c' f r₂ * (α n₁ * α n₂) ≠ 0 →
      n₂.Coprime (n₁ * q * (e * f) * (s₂ * r₂)) →
      (n₁ * r₂ * s₂, n₂) ∈ admissiblePairs T ω) :
    dispE3 α c c' a e f N M Q S R H Cl x =
      ∑ k ∈ (admissiblePairs T ω).image (matrixColor T ω),
        dispE3N α c c' a e f N M Q S R H Cl x (↑(cell T ω k)) := by
  unfold dispE3 dispE3N
  simp_rw [ite_mul_sum_sum]
  rw [sum_comm8]
  refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun s₁ _ =>
    Finset.sum_congr rfl (fun r₁ _ => Finset.sum_congr rfl (fun s₂ hs₂ =>
    Finset.sum_congr rfl (fun r₂ hr₂ => Finset.sum_congr rfl (fun n₁ hn₁ =>
    Finset.sum_congr rfl (fun n₂ hn₂ => ?_)))))))
  by_cases h1 : (s₁ * r₁).Coprime (a.natAbs * (s₂ * r₂)) ∧
      (s₂ * r₂).Coprime (a.natAbs * q * (e * f) * (s₁ * r₁))
  · rw [if_pos h1]
    simp only [if_pos h1]
    by_cases hz : c e s₁ * c' f r₁ * c e s₂ * c' f r₂ * (α n₁ * α n₂) = 0
    · have key : ∀ (Pr : Prop) {_ : Decidable Pr} (X : ℂ),
          ((c e s₁ * c' f r₁ * c e s₂ * c' f r₂ : ℝ) : ℂ) /
            ((q * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℂ) *
            (if Pr then ((α n₁ * α n₂ : ℝ) : ℂ) * X else 0) = 0 := by
        intro Pr _ X
        split_ifs
        · have : ((c e s₁ * c' f r₁ * c e s₂ * c' f r₂ : ℝ) : ℂ) * ((α n₁ * α n₂ : ℝ) : ℂ) = 0 := by
            rw [← Complex.ofReal_mul, hz, Complex.ofReal_zero]
          rw [div_mul_eq_mul_div, ← mul_assoc, this]; simp
        · simp
      rw [key]
      exact (Finset.sum_eq_zero (fun k _ => key _ _)).symm
    · by_cases h2 : n₁ ≡ n₂ [MOD q * (e * f)] ∧ n₁.Coprime (n₂ * q * (e * f) * (s₁ * r₁)) ∧
          n₂.Coprime (n₁ * q * (e * f) * (s₂ * r₂)) ∧ N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂|
      · have hp := hP q s₁ r₁ s₂ r₂ n₁ n₂ hs₂ hr₂ hn₁ hn₂ hz h2.2.2.1
        rw [if_pos h2]
        rw [← Finset.mul_sum]
        congr 1
        have hpc : (n₁ * r₂ * s₂, n₂) ∈ (↑(cell T ω (matrixColor T ω (n₁ * r₂ * s₂, n₂))) :
            Set (ℕ × ℕ)) := by
          rw [Finset.mem_coe, mem_cell]; exact ⟨hp, rfl⟩
        symm
        rw [Finset.sum_eq_single (matrixColor T ω (n₁ * r₂ * s₂, n₂))]
        · rw [if_pos ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, hpc⟩]
        · intro k _ hk
          rw [if_neg]
          intro h
          have := (mem_cell.mp (Finset.mem_coe.mp h.2.2.2.2)).2
          exact hk this.symm
        · intro hn
          exact absurd (Finset.mem_image_of_mem _ hp) hn
      · rw [if_neg h2, mul_zero]
        symm
        refine Finset.sum_eq_zero (fun k _ => ?_)
        rw [if_neg (fun h => h2 ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)]
        simp
  · rw [if_neg h1]
    simp only [if_neg h1, Finset.sum_const_zero]

/-- Reindexing the colour sum by the partition cells. -/
theorem sum_colors_eq_sum_partition (T ω : ℕ) (G : Finset (ℕ × ℕ) → ℂ) :
    ∑ k ∈ (admissiblePairs T ω).image (matrixColor T ω), G (cell T ω k) =
      ∑ C ∈ partition T ω, G C := by
  unfold partition
  symm
  refine Finset.sum_image ?_
  intro k hk k' hk' heq
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
  have hpc : p ∈ cell T ω (matrixColor T ω p) := mem_cell.mpr ⟨hp, rfl⟩
  rw [heq] at hpc
  exact (mem_cell.mp hpc).2

end

end Goldbach1745928.V7.Lichtman
