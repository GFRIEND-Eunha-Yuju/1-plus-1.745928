import Goldbach1745928.V7.Spectral.ExceptionalFixed

/-!
# Lichtman Theorem 9.1 from the published `SpectralLargeSieve` (owner: spec2)

Converts the three parts of yuju's `SpectralLargeSieve D` (DI Theorem 2) into the forms
`MaassLS`, `HoloLS`, `EisLS` used by `exceptional_fixedLevel_proved`.
-/

noncomputable section

open Complex Finset MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.V7.Spectral

/-- `C (K² + V) ≤ max C 0 · K² (1 + V)` for `K ≥ 1`, `V ≥ 0`: the published (DI) form of the
large sieve implies the weak form. -/
lemma strong_le_weak {C K V L : ℝ} (hK : 1 ≤ K) (hV : 0 ≤ V) (hL : 0 ≤ L) :
    C * (K ^ 2 + V) * L ≤ max C 0 * K ^ 2 * (1 + V) * L := by
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have h1 : K ^ 2 + V ≤ K ^ 2 * (1 + V) := by nlinarith
  have h0 : 0 ≤ K ^ 2 + V := by positivity
  calc C * (K ^ 2 + V) * L ≤ max C 0 * (K ^ 2 + V) * L := by
        gcongr; exact le_max_left _ _
    _ ≤ max C 0 * (K ^ 2 * (1 + V)) * L := by
        gcongr
    _ = _ := by ring

theorem maassLS_of {D : SpectralFamily} (h : SpectralLargeSieve D) : MaassLS D := by
  intro ε hε
  obtain ⟨C, hC⟩ := h.maass ε hε
  refine ⟨max C 0, fun q σ μ hc K hK N hN a F => (hC q σ μ hc K hK N hN a F).trans ?_⟩
  have hμ : 0 ≤ μ := by obtain ⟨-, hμ, -⟩ := lichtmanCusp_facts hc; rw [hμ]; positivity
  exact strong_le_weak hK (by positivity) (by unfold l2sq; positivity)

lemma rpow_half_eq {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    (n : ℝ) ^ (-((k : ℝ) - 1) / 2) = (Real.sqrt n ^ (k - 1))⁻¹ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_neg hn'.le]
  congr 1
  rw [Nat.cast_sub hk]; push_cast; ring

theorem holoLS_of {D : SpectralFamily} (h : SpectralLargeSieve D) : HoloLS D := by
  intro ε hε
  obtain ⟨C, hC⟩ := h.holo ε hε
  refine ⟨max C 0, fun q σ μ hc K hK N hN a G => ?_⟩
  have hμ : 0 ≤ μ := by obtain ⟨-, hμ, -⟩ := lichtmanCusp_facts hc; rw [hμ]; positivity
  refine le_trans ?_ ((hC q σ μ hc K hK N hN a).trans
    (strong_le_weak hK (by positivity) (by unfold l2sq; positivity)))
  set U := ((Finset.Icc 1 ⌊K⌋₊).filter Even).sigma (fun k => (Finset.univ : Finset (Fin ((D q).holoDim k))))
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

theorem eisLS_of {D : SpectralFamily} (h : SpectralLargeSieve D) : EisLS D := by
  intro ε hε
  obtain ⟨C, hC⟩ := h.eis ε hε
  refine ⟨max C 0, fun q σ μ hc K hK N hN a => ?_⟩
  have hμ : 0 ≤ μ := by obtain ⟨-, hμ, -⟩ := lichtmanCusp_facts hc; rw [hμ]; positivity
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
  exact ENNReal.ofReal_le_ofReal
    (hbd.trans (strong_le_weak hK (by positivity) (by unfold l2sq; positivity)))

/-- **Lichtman Theorem 9.1** from `KuznetsovHyp`, `KimSarnakHyp` and the published spectral
large sieve `SpectralLargeSieve D` (extra factor `1 + log q`, math issue 1). -/
theorem exceptional_fixedLevel_of_LS {D : SpectralFamily} (hK : KuznetsovHyp D)
    (hKS : KimSarnakHyp D) (hLS : SpectralLargeSieve D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ N X : ℝ, 1 ≤ N → 1 ≤ X → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => (D q).IsExceptional j),
            X ^ (2 * ((D q).κ j).im) * ‖maassLin (D q) j σ N a‖ ^ 2 ≤
          Cε * (1 + Real.log q) * (1 + (μ * N * X) ^ (7 / 32 : ℝ)) *
            (1 + (μ * N ^ (1 + ε)) ^ (1 - 7 / 32 : ℝ)) * l2sq N a :=
  exceptional_fixedLevel_proved hK hKS (maassLS_of hLS) (holoLS_of hLS) (eisLS_of hLS)

end Goldbach1745928.V7.Spectral
