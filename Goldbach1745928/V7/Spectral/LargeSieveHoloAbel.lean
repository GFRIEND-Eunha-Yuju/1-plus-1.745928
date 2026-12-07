import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Abel summation over a finite set of reals with monotone weights (owner: yuju)

If `b ≥ 0` is antitone on `C`, `b ≤ B`, and every downward-closed subset `C' ⊆ C` has
`‖∑_{C'} f‖ ≤ M`, then `‖∑_C b f‖ ≤ B M`.
-/

namespace Goldbach1745928.V7.Spectral

/-- Downward-closed subsets. -/
def IsLowerIn (C' C : Finset ℝ) : Prop :=
  C' ⊆ C ∧ ∀ γ ∈ C', ∀ γ' ∈ C, γ' ≤ γ → γ' ∈ C'

theorem abel_finset (f : ℝ → ℂ) (M : ℝ) :
    ∀ C : Finset ℝ, (∀ C', IsLowerIn C' C → ‖∑ γ ∈ C', f γ‖ ≤ M) →
    ∀ (b : ℝ → ℝ) (B : ℝ), 0 ≤ B → (∀ γ ∈ C, 0 ≤ b γ) → (∀ γ ∈ C, b γ ≤ B) →
      (∀ γ ∈ C, ∀ γ' ∈ C, γ ≤ γ' → b γ' ≤ b γ) →
      ‖∑ γ ∈ C, (b γ : ℂ) * f γ‖ ≤ B * M := by
  intro C
  induction C using Finset.induction_on_max with
  | empty =>
    intro hM b B hB _ _ _
    have h0 := hM ∅ ⟨Finset.empty_subset _, by simp⟩
    simp only [Finset.sum_empty, norm_zero] at h0 ⊢
    exact mul_nonneg hB h0
  | insert a s ha ih =>
    intro hM b B hB hb0 hbB hmono
    have has : a ∉ s := fun h => lt_irrefl a (ha a h)
    set c := b a with hc
    have hc0 : 0 ≤ c := hb0 a (Finset.mem_insert_self a s)
    have hcB : c ≤ B := hbB a (Finset.mem_insert_self a s)
    have hca : ∀ γ ∈ s, c ≤ b γ := fun γ hγ =>
      hmono γ (Finset.mem_insert_of_mem hγ) a (Finset.mem_insert_self a s) (ha γ hγ).le
    have hsplit : ∑ γ ∈ insert a s, (b γ : ℂ) * f γ =
        (c : ℂ) * ∑ γ ∈ insert a s, f γ + ∑ γ ∈ s, ((b γ - c : ℝ) : ℂ) * f γ := by
      rw [Finset.sum_insert has, Finset.sum_insert has, mul_add, Finset.mul_sum, add_assoc,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun γ _ => ?_
      push_cast; ring
    have hMs : ∀ C', IsLowerIn C' s → ‖∑ γ ∈ C', f γ‖ ≤ M := by
      intro C' ⟨hsub, hlow⟩
      refine hM C' ⟨hsub.trans (Finset.subset_insert a s), fun γ hγ γ' hγ' hle => ?_⟩
      rcases Finset.mem_insert.mp hγ' with rfl | h
      · exact absurd (lt_of_le_of_lt hle (ha γ (hsub hγ))) (lt_irrefl _)
      · exact hlow γ hγ γ' h hle
    have h1 := hM (insert a s) ⟨subset_refl _, fun γ _ γ' hγ' _ => hγ'⟩
    have h2 := ih hMs (fun γ => b γ - c) (B - c) (by linarith)
      (fun γ hγ => by linarith [hca γ hγ])
      (fun γ hγ => by linarith [hbB γ (Finset.mem_insert_of_mem hγ)])
      (fun γ hγ γ' hγ' hle => by
        linarith [hmono γ (Finset.mem_insert_of_mem hγ) γ' (Finset.mem_insert_of_mem hγ') hle])
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc0]
    calc c * ‖∑ γ ∈ insert a s, f γ‖ + ‖∑ γ ∈ s, ((b γ - c : ℝ) : ℂ) * f γ‖
        ≤ c * M + (B - c) * M := add_le_add (mul_le_mul_of_nonneg_left h1 hc0) h2
      _ = B * M := by ring

end Goldbach1745928.V7.Spectral
