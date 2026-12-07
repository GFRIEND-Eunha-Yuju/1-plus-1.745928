import Goldbach1745928.V7.Spectral.Thm102Holo
import Goldbach1745928.V7.Spectral.Thm102EisMeas

/-!
# Spectral layer, Theorem 10.2: the strong large sieve at the two cusps of a block (owner: yuju)

The three parts of `SpectralLargeSieve D` (DI Theorem 2), with nonnegative constants, at
the cusps `∞` (`σ = 1`) and `1/s` (`σ = sigmaCusp r s`) of `Γ₀(rs)`, both with
`μ = 1/(rs)`, in the shapes taken by `reg_block`, `holo_block`, `eis_block`.
-/

noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- The two cusps of a block are Lichtman cusps with `μ = 1/(rs)`. -/
lemma blk_cusp {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : Nat.Coprime r s) (τ : SL2R)
    (hτ : τ = 1 ∨ τ = sigmaCusp r s) : LichtmanCusp (r * s) τ (1 / ((r * s : ℕ) : ℝ)) := by
  rcases hτ with rfl | rfl
  · exact LichtmanCusp.infty (r * s) (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega)
      (by omega)))
  · have e : (1 : ℝ) / ((r * s : ℕ) : ℝ) = 1 / ((r : ℝ) * s) := by push_cast; ring
    rw [e]; exact LichtmanCusp.invS r s hr hs hrs

lemma maass_strong {D : SpectralFamily} (h : SpectralLargeSieve D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
            ‖maassLin (D q) j σ N a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
          C * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
  obtain ⟨C, hC⟩ := h.maass ε hε
  refine ⟨max C 0, le_max_right _ _, fun q σ μ hc K hK N hN a F => (hC q σ μ hc K hK N hN a F).trans ?_⟩
  have hμ : 0 ≤ μ := by obtain ⟨-, hμ, -⟩ := lichtmanCusp_facts hc; rw [hμ]; positivity
  have : 0 ≤ (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by unfold l2sq; positivity
  have := mul_le_mul_of_nonneg_right (le_max_left C 0) this
  linarith [mul_assoc C (K ^ 2 + μ * N ^ (1 + ε)) (l2sq N a),
    mul_assoc (max C 0) (K ^ 2 + μ * N ^ (1 + ε)) (l2sq N a)]

lemma holo_strong {D : SpectralFamily} (h : SpectralLargeSieve D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∀ G : Finset (Σ k : ℕ, Fin ((D q).holoDim k)),
        ∑ p ∈ G.filter (fun p => Even p.1 ∧ 2 ≤ p.1 ∧ (p.1 : ℝ) ≤ K),
            ((p.1 - 1).factorial : ℝ) / (4 * Real.pi) ^ (p.1 - 1) * ‖holoS (D q) σ p N a‖ ^ 2 ≤
          C * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
  obtain ⟨C, hC⟩ := h.holo ε hε
  refine ⟨max C 0, le_max_right _ _, fun q σ μ hc K hK N hN a G => ?_⟩
  have hμ : 0 ≤ μ := by obtain ⟨-, hμ, -⟩ := lichtmanCusp_facts hc; rw [hμ]; positivity
  have hX : 0 ≤ (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by unfold l2sq; positivity
  refine le_trans ?_ ((hC q σ μ hc K hK N hN a).trans ?_)
  · set U := ((Finset.Icc 1 ⌊K⌋₊).filter Even).sigma
      (fun k => (Finset.univ : Finset (Fin ((D q).holoDim k))))
    have hsub : G.filter (fun p => Even p.1 ∧ 2 ≤ p.1 ∧ (p.1 : ℝ) ≤ K) ⊆ U := by
      intro p hp
      rw [Finset.mem_filter] at hp
      simp only [U, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ,
        and_true]
      exact ⟨⟨by omega, Nat.le_floor hp.2.2.2⟩, hp.2.1⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity).trans ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j _ => le_of_eq ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    rw [← holoLin_eq_holoS (D q) σ ⟨k, j⟩ hk1]
  · have := mul_le_mul_of_nonneg_right (le_max_left C 0) hX
    linarith [mul_assoc C (K ^ 2 + μ * N ^ (1 + ε)) (l2sq N a),
      mul_assoc (max C 0) (K ^ 2 + μ * N ^ (1 + ε)) (l2sq N a)]

lemma eis_strong {D : SpectralFamily} (h : SpectralLargeSieve D) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
        (∀ c, IntegrableOn (fun r => ‖eisLin (D q) c σ N a r‖ ^ 2) (Set.Icc (-K) K)) ∧
        ∑ c, ∫ r in (-K)..K, ‖eisLin (D q) c σ N a r‖ ^ 2 ≤
          C * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
  obtain ⟨C, hC⟩ := h.eis ε hε
  refine ⟨max C 0, le_max_right _ _, fun q σ μ hc K hK N hN a => ?_⟩
  obtain ⟨h1, h2⟩ := hC q σ μ hc K hK N hN a
  refine ⟨h1, h2.trans ?_⟩
  have hμ : 0 ≤ μ := by obtain ⟨-, hμ, -⟩ := lichtmanCusp_facts hc; rw [hμ]; positivity
  have hX : 0 ≤ (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by unfold l2sq; positivity
  have := mul_le_mul_of_nonneg_right (le_max_left C 0) hX
  linarith [mul_assoc C (K ^ 2 + μ * N ^ (1 + ε)) (l2sq N a),
    mul_assoc (max C 0) (K ^ 2 + μ * N ^ (1 + ε)) (l2sq N a)]

/-- Raising the constant of a large-sieve bound. -/
lemma ls_mono {C C' K V L : ℝ} (hCC : C ≤ C') (hK : 0 ≤ K ^ 2 + V) (hL : 0 ≤ L)
    {x : ℝ} (hx : x ≤ C * (K ^ 2 + V) * L) : x ≤ C' * (K ^ 2 + V) * L :=
  hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC hK) hL)

end Thm102S

end Goldbach1745928.V7.Spectral
