import Goldbach1745928.V7.Spectral.Exceptional95

/-!
# Theorems 9.1 and 9.5 from the weak-form large sieve (owner: spec2)

spec1 proves the parts of DI Theorem 2 in the weak form `Cε K² (1 + μN^{1+ε}) ‖a‖²`:
* Maass: `spectralLargeSieve_maass hK hKS` (Proof.lean), whose statement is `MaassLS D`;
* Eisenstein: `spectralLargeSieve_eis_proved hK` (spec1, `LargeSieveEis.lean`), whose statement
  is `EisLSWeak D` below;
* holomorphic: `HoloLS D` (open, spec1, from `KuznetsovHyp.petersson`); if spec1 states it as
  the weak form of `SpectralLargeSieve.holo`, i.e. `HoloLSWeak D`, use `holoLS_of_weak`.

Wiring in Proof.lean (once the holomorphic part `hH : HoloLS D` exists):
`exceptional_fixedLevel_of_weak hK hKS (spectralLargeSieve_maass hK hKS)
   (spectralLargeSieve_eis_proved hK) hH`, and the same for `exceptional_average_interval_of_weak`.
-/

noncomputable section

open Complex Finset MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.V7.Spectral

/-- The statement of spec1's `spectralLargeSieve_eis_proved` (weak form, interval integrals). -/
def EisLSWeak (D : SpectralFamily) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
    ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      (∀ c, IntegrableOn (fun r => ‖eisLin (D q) c σ N a r‖ ^ 2) (Set.Icc (-K) K)) ∧
      ∑ c, ∫ r in (-K)..K, ‖eisLin (D q) c σ N a r‖ ^ 2 ≤
        Cε * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a

theorem eisLS_of_weak {D : SpectralFamily} (h : EisLSWeak D) : EisLS D := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C, fun q σ μ hc K hK N hN a => ?_⟩
  obtain ⟨hint, hbd⟩ := hC q σ μ hc K hK N hN a
  have hKK : -K ≤ K := by linarith
  have hc' : ∀ c, ∫⁻ r in Set.Icc (-K) K,
      ENNReal.ofReal (‖∑ n ∈ dyadic N, a n * (D q).eis c σ n r‖ ^ 2) =
      ENNReal.ofReal (∫ r in (-K)..K, ‖eisLin (D q) c σ N a r‖ ^ 2) := by
    intro c
    rw [intervalIntegral.integral_of_le hKK, ← integral_Icc_eq_integral_Ioc,
      ofReal_integral_eq_lintegral_ofReal (hint c)
        (Filter.Eventually.of_forall fun r => by positivity)]
    rfl
  simp_rw [hc']
  rw [← ENNReal.ofReal_sum_of_nonneg fun c _ =>
    intervalIntegral.integral_nonneg hKK fun r _ => by positivity]
  exact ENNReal.ofReal_le_ofReal hbd

/-- The holomorphic field of `SpectralLargeSieve` in the weak form (the expected shape of
spec1's holomorphic large sieve). -/
def HoloLSWeak (D : SpectralFamily) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
    ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∑ k ∈ (Finset.Icc 1 ⌊K⌋₊).filter Even, ∑ j : Fin ((D q).holoDim k),
          ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
            ‖holoLin (D q) k j σ N a‖ ^ 2 ≤
        Cε * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a

theorem holoLS_of_weak {D : SpectralFamily} (h : HoloLSWeak D) : HoloLS D := by
  intro ε hε
  obtain ⟨C, hC⟩ := h ε hε
  refine ⟨C, fun q σ μ hc K hK N hN a G => ?_⟩
  refine le_trans ?_ (hC q σ μ hc K hK N hN a)
  set U := ((Finset.Icc 1 ⌊K⌋₊).filter Even).sigma
    (fun k => (Finset.univ : Finset (Fin ((D q).holoDim k))))
  have hsub : G.filter (fun p => Even p.1 ∧ 2 ≤ p.1 ∧ (p.1 : ℝ) ≤ K) ⊆ U := by
    intro p hp
    rw [Finset.mem_filter] at hp
    simp only [U, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_univ, and_true]
    exact ⟨⟨by omega, Nat.le_floor hp.2.2.2⟩, hp.2.1⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity).trans ?_
  rw [Finset.sum_sigma]
  refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun j _ => le_of_eq ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have e : ∑ n ∈ dyadic N, a n * holoCoef (D q) σ ⟨k, j⟩ n = holoLin (D q) k j σ N a := by
    unfold holoLin holoCoef
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [rpow_half_eq (pos_of_mem_dyadic hn) hk1]
    ring
  rw [e]

/-- **Lichtman Theorem 9.1** (`exceptional_fixedLevel` of Proof.lean) from the weak-form large
sieve: Maass (`spectralLargeSieve_maass`), Eisenstein (`spectralLargeSieve_eis_proved`),
holomorphic (`HoloLS`). -/
theorem exceptional_fixedLevel_of_weak {D : SpectralFamily} (hK : KuznetsovHyp D)
    (hKS : KimSarnakHyp D) (hM : MaassLS D) (hE : EisLSWeak D) (hH : HoloLS D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ N X : ℝ, 1 ≤ N → 1 ≤ X → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => (D q).IsExceptional j),
            X ^ (2 * ((D q).κ j).im) * ‖maassLin (D q) j σ N a‖ ^ 2 ≤
          Cε * (1 + Real.log q) * (1 + (μ * N * X) ^ (7 / 32 : ℝ)) *
            (1 + (μ * N ^ (1 + ε)) ^ (1 - 7 / 32 : ℝ)) * l2sq N a :=
  exceptional_fixedLevel_proved hK hKS hM hH (eisLS_of_weak hE)

/-- **Lichtman Theorem 9.5** (`exceptional_average_interval` of Proof.lean) from the weak-form
large sieve. -/
theorem exceptional_average_interval_of_weak {D : SpectralFamily} (hK : KuznetsovHyp D)
    (hKS : KimSarnakHyp D) (hM : MaassLS D) (hE : EisLSWeak D) (hH : HoloLS D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ Q X N : ℝ, 1 ≤ Q → 1 ≤ X → 1 ≤ N →
      ∀ N₁ : ℝ, N < N₁ → N₁ ≤ 2 * N → ∀ F : (q : ℕ) → Finset (D q).MaassIdx,
        ∑ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, ∑ j ∈ (F q).filter (fun j => (D q).IsExceptional j),
            X ^ (4 * ((D q).κ j).im) *
              ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N₁⌋₊, (D q).ρ j 1 n‖ ^ 2 ≤
          Cε * (Q * N) ^ ε * (1 + (N * X ^ 2 / (Q + N) ^ 2) ^ (7 / 32 : ℝ)) *
            (Q + N) * N :=
  exceptional_average_interval_proved hK hKS hM hH (eisLS_of_weak hE)

end Goldbach1745928.V7.Spectral
