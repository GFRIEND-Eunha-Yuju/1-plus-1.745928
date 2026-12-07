import Goldbach1745928.V7.Spectral.LargeSieveCuspEnt
import Goldbach1745928.V7.Spectral.LargeSieveBilin

/-!
# Bilinear Kloosterman large sieve at a general cusp (owner: spec1)

For a scaling matrix `σ` with lower-left entries in `qℤ` and integral diagonal (Lichtman's
cusps `∞`, `1/s`), any finite set `C` of moduli `γ ≤ G` and weights `|w_γ| ≤ W`:
`|∑_{γ ∈ C} w_γ ∑_{m,n} α_m β_n S_{σσ}(m,n;γ)| ≤ W Λ(N, q/G²) ‖α‖ ‖β‖`.
-/

noncomputable section

open Finset AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Spectral

/-- With integral diagonal, the double coset representatives with modulus `γ` are finite. -/
lemma reps_finite {q : ℕ} {σ : SL2R} (hdi : DiagInt q σ) (γ : ℝ) :
    (doubleCosetReps q σ σ γ).Finite := by
  refine Set.Finite.subset (((Set.finite_Icc (0 : ℤ) ⌈γ⌉).prod
    (Set.finite_Icc (0 : ℤ) ⌈γ⌉)).image (fun z : ℤ × ℤ => ((z.1 : ℝ), (z.2 : ℝ)))) ?_
  intro p hp
  obtain ⟨-, ha0, haγ, hd0, hdγ, h, hh, -, e00, e11⟩ := exists_of_mem_reps hp
  obtain ⟨⟨a, ha⟩, ⟨d, hd⟩⟩ := hdi h hh
  refine ⟨(a, d), ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · have : (0 : ℝ) ≤ a := by rw [← ha, e00]; exact ha0
    exact_mod_cast this
  · have : (a : ℝ) ≤ ⌈γ⌉ := by rw [← ha, e00]; exact haγ.le.trans (Int.le_ceil γ)
    exact_mod_cast this
  · have : (0 : ℝ) ≤ d := by rw [← hd, e11]; exact hd0
    exact_mod_cast this
  · have : (d : ℝ) ≤ ⌈γ⌉ := by rw [← hd, e11]; exact hdγ.le.trans (Int.le_ceil γ)
    exact_mod_cast this
  · ext
    · show (a : ℝ) = p.1; rw [← ha, e00]
    · show (d : ℝ) = p.2; rw [← hd, e11]

/-- The finset of representatives with modulus `γ`. -/
def repsFin {q : ℕ} {σ : SL2R} (hdi : DiagInt q σ) (γ : ℝ) : Finset (ℝ × ℝ) :=
  (reps_finite hdi γ).toFinset

lemma kloostermanSum_eq_sum {q : ℕ} {σ : SL2R} (hdi : DiagInt q σ) (m n : ℤ) (γ : ℝ) :
    kloostermanSum q σ σ m n γ =
      ∑ p ∈ repsFin hdi γ, eAdd (((m : ℝ) * p.1 + (n : ℝ) * p.2) / γ) := by
  unfold kloostermanSum repsFin
  exact finsum_mem_eq_finite_toFinset_sum _ _

/-- The bilinear form with `S_{σσ}` opened into exponential sums. -/
lemma bilin_expand {q : ℕ} {σ : SL2R} (hdi : DiagInt q σ) (M : ℤ) (N : ℕ) (α β : ℤ → ℂ)
    (γ : ℝ) :
    ∑ m ∈ Finset.Icc (M + 1) (M + N), ∑ n ∈ Finset.Icc (M + 1) (M + N),
        α m * β n * kloostermanSum q σ σ m n γ =
      ∑ p ∈ repsFin hdi γ, expSum M N α (p.1 / γ) * expSum M N β (p.2 / γ) := by
  unfold expSum
  simp_rw [Finset.sum_mul_sum, kloostermanSum_eq_sum hdi, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [charReal_eq_eAdd, charReal_eq_eAdd]
  have : eAdd (((m : ℝ) * p.1 + (n : ℝ) * p.2) / γ) =
      eAdd ((m : ℝ) * (p.1 / γ)) * eAdd ((n : ℝ) * (p.2 / γ)) := by
    rw [← Kl.eAdd_add]; congr 1; ring
  rw [this]; ring

lemma largeSieveBound_nonneg' (N q : ℕ) (G : ℝ) : 0 ≤ largeSieveBound N ((q : ℝ) / G ^ 2) := by
  unfold largeSieveBound; positivity

/-- **Bilinear Kloosterman large sieve at a general cusp.** -/
theorem bilinKl_conj {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ}
    (hC : ∀ γ ∈ C, γ ≤ G) (M : ℤ) (N : ℕ) (α β : ℤ → ℂ) (w : ℝ → ℂ) (W : ℝ)
    (hw : ∀ γ, ‖w γ‖ ≤ W) :
    ‖∑ γ ∈ C, w γ *
        ∑ m ∈ Finset.Icc (M + 1) (M + N), ∑ n ∈ Finset.Icc (M + 1) (M + N),
          α m * β n * kloostermanSum q σ σ m n γ‖ ≤
      W * largeSieveBound N ((q : ℝ) / G ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖α n‖ ^ 2) *
        Real.sqrt (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖β n‖ ^ 2) := by
  set S := C.sigma (fun γ => repsFin hdi γ)
  set Λ := largeSieveBound N ((q : ℝ) / G ^ 2)
  have hW : 0 ≤ W := (norm_nonneg _).trans (hw 0)
  have hΛ : 0 ≤ Λ := largeSieveBound_nonneg' N q G
  have hS : RepFamily q σ G S := by
    intro x hx
    rw [Finset.mem_sigma] at hx
    exact ⟨hC _ hx.1, (Set.Finite.mem_toFinset _).mp hx.2⟩
  set A : (Σ _ : ℝ, ℝ × ℝ) → ℝ := fun x => ‖expSum M N α (ptL x)‖
  set B : (Σ _ : ℝ, ℝ × ℝ) → ℝ := fun x => ‖expSum M N β (ptR x)‖
  have step1 : ‖∑ γ ∈ C, w γ *
        ∑ m ∈ Finset.Icc (M + 1) (M + N), ∑ n ∈ Finset.Icc (M + 1) (M + N),
          α m * β n * kloostermanSum q σ σ m n γ‖ ≤ W * ∑ x ∈ S, A x * B x := by
    rw [Finset.sum_sigma, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ _ => ?_)
    rw [norm_mul, bilin_expand hdi]
    refine mul_le_mul (hw γ) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_))
      (norm_nonneg _) hW
    rw [norm_mul]; rfl
  have step2 := Real.sum_mul_le_sqrt_mul_sqrt S A B
  have hA : ∑ x ∈ S, A x ^ 2 ≤ Λ * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖α n‖ ^ 2 :=
    conjLargeSieveL hq hσ hll S hS M N α
  have hB : ∑ x ∈ S, B x ^ 2 ≤ Λ * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖β n‖ ^ 2 :=
    conjLargeSieveR hq hσ hll S hS M N β
  refine step1.trans ?_
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (step2.trans ?_) hW
  have e : Λ * (Real.sqrt (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖α n‖ ^ 2) *
      Real.sqrt (∑ n ∈ Finset.Icc (M + 1) (M + N), ‖β n‖ ^ 2)) =
      Real.sqrt (Λ * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖α n‖ ^ 2) *
        Real.sqrt (Λ * ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖β n‖ ^ 2) := by
    rw [Real.sqrt_mul hΛ, Real.sqrt_mul hΛ]
    rw [show Λ = Real.sqrt Λ * Real.sqrt Λ from (Real.mul_self_sqrt hΛ).symm]
    rw [Real.sqrt_mul_self (Real.sqrt_nonneg _)]; ring
  rw [e]
  exact mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hB) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)

end Goldbach1745928.V7.Spectral
