import Goldbach1745928.V7.Spectral.LargeSieveHoloK2c
import Goldbach1745928.V7.Spectral.LargeSieveHoloK4

/-!
# Holomorphic strong large sieve, K5: assembly of `holoKer_bilin_le` (owner: yuju)

`KB(holoKer) = ∑'_γ g γ`; each finite partial sum splits into `γ ≤ N^{1-δ}` (`holoKer_small`),
`N^{1-δ} < γ ≤ 64πN` (`holoKer_medium`), `γ > 64πN` (`holoKer_large`), `δ = min ε 1 / 3`;
bounded `N` by the weight-by-weight bound `holoKer_bilin_perk`.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

lemma holoKer_term_eq (S : Finset ℕ) (w : ℕ → ℝ) (c : ℂ) (x : ℝ) :
    c * holoKer S w x = ∑ k ∈ S, (((w k * ((k - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * (-1 : ℂ) ^ (k / 2) *
      (c * besselJ ((k : ℂ) - 1) x) := by
  unfold holoKer
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem holoKer_bilin_le_proved :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ n : ℕ, (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1 →
      ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      (∀ k ∈ holoS n, ∀ m n : ℕ, 0 < m → 0 < n → Summable (fun γ : modulusSet q σ σ =>
          (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
            besselJ ((k : ℂ) - 1) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ))) →
        ‖kloostermanBilin q σ N a (holoKer (holoS n) (holoWt K))‖ ≤
          C * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
  classical
  intro ε hε
  set δ := min ε 1 / 3 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; have := lt_min hε one_pos; positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef]; have := min_le_right ε 1; linarith
  have hδε : 2 * δ ≤ ε := by rw [hδdef]; have := min_le_left ε 1; linarith
  obtain ⟨C1, N0, hC1, H1⟩ := HK1.holoKer_small hδ hδ1
  obtain ⟨C2, hC2, H2⟩ := HK2.holoKer_medium δ hδ hδ1
  obtain ⟨C3, hC3, H3⟩ := holoKer_large δ hδ hδ1
  obtain ⟨Cp, hCp, Hp⟩ := holoKer_bilin_perk δ hδ hδ1
  set M0 := max N0 1 with hM0
  have hM01 : 1 ≤ M0 := le_max_right _ _
  set Cs := C1 + C2 + C3 with hCs
  refine ⟨Cs + Cp * (1 + M0 ^ 2), by positivity, fun q σ μ hc K hK n hn N hN a hsum => ?_⟩
  have hμ0 : 0 ≤ μ := by rw [lichtmanCusp_mu hc]; positivity
  have hμ1 : μ ≤ 1 := by
    obtain ⟨hq, -⟩ := lichtmanCusp_props hc
    rw [lichtmanCusp_mu hc, div_le_one (by exact_mod_cast hq)]; exact_mod_cast hq
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  have hN0 : 0 < N := by linarith
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hP0 : 0 ≤ μ * N ^ (1 + ε) := by positivity
  have hX : 0 ≤ (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by positivity
  by_cases hNM : N < M0
  · -- bounded `N`
    have h := Hp q σ μ hc K hK n hn N hN a hsum
    refine h.trans ?_
    have hNd : N ^ (1 + δ) ≤ M0 ^ 2 := by
      calc N ^ (1 + δ) ≤ M0 ^ (1 + δ) := Real.rpow_le_rpow hN0.le hNM.le (by positivity)
        _ ≤ M0 ^ ((2 : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hM01 (by push_cast; linarith)
        _ = M0 ^ 2 := by rw [Real.rpow_natCast]
    have h1 : 1 + μ * N ^ (1 + δ) ≤ 1 + M0 ^ 2 := by
      have : μ * N ^ (1 + δ) ≤ 1 * M0 ^ 2 := mul_le_mul hμ1 hNd (by positivity) zero_le_one
      linarith
    calc Cp * K ^ 2 * (1 + μ * N ^ (1 + δ)) * l2sq N a
        ≤ Cp * K ^ 2 * (1 + M0 ^ 2) * l2sq N a := by gcongr
      _ = Cp * (1 + M0 ^ 2) * (K ^ 2 * l2sq N a) := by ring
      _ ≤ (Cs + Cp * (1 + M0 ^ 2)) * ((K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a) := by
          have : K ^ 2 * l2sq N a ≤ (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by gcongr; linarith
          have h3 : 0 ≤ Cs * ((K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a) := by positivity
          have h4 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ Cp * (1 + M0 ^ 2))
          nlinarith
      _ = _ := by ring
  · push Not at hNM
    have hN1 : 1 ≤ N := hM01.trans hNM
    have hNN0 : N0 ≤ N := (le_max_left _ _).trans hNM
    set g : modulusSet q σ σ → ℂ := fun γ => ∑ m ∈ dyadic N, ∑ n' ∈ dyadic N, conj (a m) * a n' *
      ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n' γ *
        holoKer (holoS n) (holoWt K) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n'|) / γ)) with hg
    have hsm : ∀ m ∈ dyadic N, ∀ n' ∈ dyadic N, Summable (fun γ : modulusSet q σ σ =>
        (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n' γ *
          holoKer (holoS n) (holoWt K) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n'|) / γ)) := by
      intro m hm n' hn'
      have e : (fun γ : modulusSet q σ σ =>
          (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n' γ *
            holoKer (holoS n) (holoWt K) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n'|) / γ)) =
          fun γ : modulusSet q σ σ => ∑ k ∈ holoS n, (((holoWt K k * ((k - 1 : ℕ) : ℝ)) : ℝ) : ℂ) * (-1 : ℂ) ^ (k / 2) *
            ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n' γ *
              besselJ ((k : ℂ) - 1) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n'|) / γ)) := by
        funext γ
        exact holoKer_term_eq _ _ _ _
      rw [e]
      exact summable_sum fun k hk =>
        (hsum k hk m n' (mem_dyadic_pos hm) (mem_dyadic_pos hn')).mul_left _
    have hswap : kloostermanBilin q σ N a (holoKer (holoS n) (holoWt K)) = ∑' γ, g γ := by
      unfold kloostermanBilin kloostermanSide
      simp only [hg, Int.cast_natCast]
      symm
      rw [Summable.tsum_finsetSum fun m hm => summable_sum fun n' hn' => (hsm m hm n' hn').mul_left _]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Summable.tsum_finsetSum fun n' hn' => (hsm m hm n' hn').mul_left _]
      refine Finset.sum_congr rfl fun n' hn' => ?_
      rw [tsum_mul_left]
    have hgs : Summable g :=
      summable_sum fun m hm => summable_sum fun n' hn' => (hsm m hm n' hn').mul_left _
    rw [hswap]
    have hd1 : N ^ (1 + δ) ≤ N ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hd2 : N ^ (1 + 2 * δ) ≤ N ^ (1 + ε) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    set B := (Cs + Cp * (1 + M0 ^ 2)) * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a with hB
    have hfin : ∀ F : Finset (modulusSet q σ σ), ‖∑ γ ∈ F, g γ‖ ≤ B := by
      intro F
      rw [← Finset.sum_filter_add_sum_filter_not F
        (fun γ : modulusSet q σ σ => (γ : ℝ) ≤ N ^ (1 - δ))]
      rw [← Finset.sum_filter_add_sum_filter_not (F.filter fun γ : modulusSet q σ σ => ¬ (γ : ℝ) ≤ N ^ (1 - δ))
        (fun γ : modulusSet q σ σ => (γ : ℝ) ≤ 64 * Real.pi * N)]
      have hA := H1 q σ μ hc N hNN0 a (F.filter fun γ : modulusSet q σ σ => (γ : ℝ) ≤ N ^ (1 - δ))
        (fun γ hγ => (Finset.mem_filter.mp hγ).2) K hK n hn
      have hBm := H2 q σ μ hc N hN1 a ((F.filter fun γ : modulusSet q σ σ =>
          ¬ (γ : ℝ) ≤ N ^ (1 - δ)).filter fun γ : modulusSet q σ σ => (γ : ℝ) ≤ 64 * Real.pi * N)
        (fun γ hγ => by
        rw [Finset.mem_filter, Finset.mem_filter] at hγ
        exact ⟨lt_of_not_ge hγ.1.2, hγ.2⟩) K hK n hn
      have hCl := H3 q σ μ hc N hN a ((F.filter fun γ : modulusSet q σ σ =>
          ¬ (γ : ℝ) ≤ N ^ (1 - δ)).filter fun γ : modulusSet q σ σ => ¬ (γ : ℝ) ≤ 64 * Real.pi * N)
        (fun γ hγ => by
        rw [Finset.mem_filter] at hγ
        exact lt_of_not_ge hγ.2) K hK n
      simp only [hBlk] at hA hBm hCl
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add hA ((norm_add_le _ _).trans (add_le_add hBm hCl))).trans ?_
      have e1 : C1 * μ * N ^ (1 + δ) * l2sq N a ≤ C1 * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
        have : μ * N ^ (1 + δ) ≤ K ^ 2 + μ * N ^ (1 + ε) := by
          have := mul_le_mul_of_nonneg_left hd1 hμ0; linarith
        calc C1 * μ * N ^ (1 + δ) * l2sq N a = C1 * (μ * N ^ (1 + δ)) * l2sq N a := by ring
          _ ≤ _ := by gcongr
      have e2 : C2 * μ * N ^ (1 + 2 * δ) * l2sq N a ≤ C2 * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
        have : μ * N ^ (1 + 2 * δ) ≤ K ^ 2 + μ * N ^ (1 + ε) := by
          have := mul_le_mul_of_nonneg_left hd2 hμ0; linarith
        calc C2 * μ * N ^ (1 + 2 * δ) * l2sq N a = C2 * (μ * N ^ (1 + 2 * δ)) * l2sq N a := by ring
          _ ≤ _ := by gcongr
      have e3 : C3 * (1 + μ * N ^ (1 + δ)) * l2sq N a ≤ C3 * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by
        have : 1 + μ * N ^ (1 + δ) ≤ K ^ 2 + μ * N ^ (1 + ε) := by
          have := mul_le_mul_of_nonneg_left hd1 hμ0; linarith
        gcongr
      have e4 : 0 ≤ Cp * (1 + M0 ^ 2) * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a := by positivity
      rw [hB, hCs]
      nlinarith
    exact le_of_tendsto' hgs.hasSum.norm hfin

end Goldbach1745928.V7.Spectral
