import Goldbach1745928.V7.Spectral.LargeSieveL8HBlk
import Goldbach1745928.V7.Spectral.LargeSieveSigma

/-!
# L8e: sums over dyadic γ-blocks for finite sets of moduli (owner: spec3)

* `sum_blocks`: a finite sum over `F ⊆ modulusSet` splits into dyadic blocks `[G/2, G]`,
  `G = q 2^{k+1}` (the `hfin` step of spec1's `sigma_bound_gen`).
* `sigmaF_bound`: `‖∑_{γ∈F} ∑∑ ā a γ⁻¹ S cosW θ‖ ≤ Cσ μ (θN)^{1+δ} ‖a‖²`, θ ≥ 1, any finite `F`.
* `TF_bound`: `‖∑_{γ∈F} ∑∑ ā a γ⁻¹ S x sin(sx)‖ ≤ C N^ε μ (sN)^{1+δ} ‖a‖²` for `F ⊆ (N^{1-ε}, ∞)`.
-/

noncomputable section

open Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral.L8

open Goldbach1745928.V7.Spectral

lemma sum_blocks {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hll : LowerLeftDvd q σ) (g : ℝ → ℂ)
    (F : Finset (modulusSet q σ σ)) (b : ℕ → ℝ)
    (hb : ∀ k : ℕ, ∀ C : Finset ℝ, (∀ γ ∈ C, (∃ γ' ∈ F, (γ' : ℝ) = γ) ∧
      (q : ℝ) * 2 ^ (k + 1) / 2 ≤ γ ∧ γ ≤ (q : ℝ) * 2 ^ (k + 1)) → ‖∑ γ ∈ C, g γ‖ ≤ b k) :
    ∃ S : Finset ℕ, ‖∑ γ ∈ F, g γ‖ ≤ ∑ k ∈ S, b k := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set F' : Finset ℝ := F.map (Function.Embedding.subtype _)
  have e1 : ∑ γ ∈ F, g γ = ∑ γ ∈ F', g γ := by rw [Finset.sum_map]; rfl
  set kf : ℝ → ℕ := fun γ => Nat.log 2 ⌊γ / q⌋₊
  refine ⟨F'.image kf, ?_⟩
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (t := F'.image kf)
    (fun γ hγ => Finset.mem_image_of_mem kf hγ)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hb k _ ?_)
  intro γ hγ
  rw [Finset.mem_filter] at hγ
  obtain ⟨hγF, hk⟩ := hγ
  obtain ⟨γ', hγ'F, rfl⟩ := Finset.mem_map.mp hγF
  refine ⟨⟨γ', hγ'F, rfl⟩, ?_⟩
  obtain ⟨z, hz1, hz⟩ := modulus_eq_mul hll γ'.2
  simp only [Function.Embedding.coe_subtype] at hk ⊢
  rw [hz] at hk ⊢
  have hfl : ⌊(q : ℝ) * z / q⌋₊ = z := by
    rw [mul_div_cancel_left₀ _ hq0.ne', Nat.floor_natCast]
  simp only [kf, hfl] at hk
  have h1 : 2 ^ k ≤ z := hk ▸ Nat.pow_log_le_self 2 (by omega)
  have h2 : z < 2 ^ (k + 1) := hk ▸ Nat.lt_pow_succ_log_self (by norm_num) z
  have h1r : (2 : ℝ) ^ k ≤ z := by exact_mod_cast h1
  have h2r : (z : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast h2.le
  constructor
  · rw [pow_succ]; nlinarith
  · nlinarith

/-- The cosine form over a finite set of moduli. -/
theorem sigmaF_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N →
      ∀ θ : ℝ, 1 ≤ θ → ∀ a : ℕ → ℂ, ∀ F : Finset (modulusSet q σ σ),
        ‖∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
            ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * cosW θ m n γ)‖ ≤
          Cσ * μ * (θ * N) ^ (1 + δ) * l2sq N a := by
  obtain ⟨C, hC0, hC⟩ := block_sum_le δ hδ hδ1
  refine ⟨C, hC0, fun q σ μ hc N hN θ hθ a F => ?_⟩
  obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
  rw [lichtmanCusp_mu hc]
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨S, hS⟩ := sum_blocks hq hll (fun γ : ℝ => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
      conj (a m) * a n * ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * cosW θ m n γ))
    F (fun k => blockMaj q N θ ((q : ℝ) * 2 ^ (k + 1)) * l2sq N a)
    (fun k C hC' => block_le hq hσ hll hdi C (by positivity) (fun γ hγ => (hC' γ hγ).2) N θ hN
      (by linarith) a)
  refine hS.trans ?_
  rw [← Finset.sum_mul]
  have := hC q hq N θ hN hθ S
  calc (∑ k ∈ S, blockMaj q N θ ((q : ℝ) * 2 ^ (k + 1))) * l2sq N a
      ≤ (C * (θ * N) ^ (1 + δ) / q) * l2sq N a := mul_le_mul_of_nonneg_right this hl
    _ = _ := by ring

lemma blockMaj_nonneg (q : ℕ) {N θ G : ℝ} (hN : 0 ≤ N) (hθ : 0 ≤ θ) (hG : 0 < G) :
    0 ≤ blockMaj q N θ G := by
  have hlam : 0 ≤ lsLam q G := by unfold lsLam; positivity
  have hm : 0 ≤ min 1 (16 * Real.pi * θ * N / G) := le_min zero_le_one (by positivity)
  unfold blockMaj
  positivity

lemma N_div_le_rpow {N ε G : ℝ} (hN : 1 ≤ N) (hG : N ^ (1 - ε) < G) : N / G ≤ N ^ ε := by
  have hp : 0 < N ^ (1 - ε) := Real.rpow_pos_of_pos (by linarith) _
  have e : N = N ^ (1 - ε) * N ^ ε := by
    rw [← Real.rpow_add (by linarith)]; simp
  calc N / G ≤ N / N ^ (1 - ε) := div_le_div_of_nonneg_left (by linarith) hp hG.le
    _ = N ^ ε := by
      rw [div_eq_iff hp.ne', mul_comm]; exact e

/-- The derivative form over a finite set of large moduli. -/
theorem TF_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 ≤ N → ∀ ε : ℝ, 0 ≤ ε →
      ∀ s : ℝ, 1 ≤ s → ∀ a : ℕ → ℂ, ∀ F : Finset (modulusSet q σ σ),
        (∀ γ ∈ F, N ^ (1 - ε) < (γ : ℝ)) →
        ‖∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
            ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * xsW s m n γ)‖ ≤
          C * N ^ ε * μ * (s * N) ^ (1 + δ) * l2sq N a := by
  obtain ⟨C, hC0, hC⟩ := block_sum_le δ hδ hδ1
  refine ⟨(2 + 16 * Real.pi) * C, by positivity, fun q σ μ hc N hN ε hε s hs a F hF => ?_⟩
  obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
  rw [lichtmanCusp_mu hc]
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
  have hNe : 1 ≤ N ^ ε := Real.one_le_rpow hN hε
  set A := (2 + 16 * Real.pi) * N ^ ε with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨S, hS⟩ := sum_blocks hq hll (fun γ : ℝ => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
      conj (a m) * a n * ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * xsW s m n γ))
    F (fun k => A * blockMaj q N s ((q : ℝ) * 2 ^ (k + 1)) * l2sq N a) (fun k C' hC' => by
      have hG : (0 : ℝ) < (q : ℝ) * 2 ^ (k + 1) := by positivity
      have hB0 := blockMaj_nonneg q (N := N) (θ := s) (by linarith) (by linarith) hG
      rcases C'.eq_empty_or_nonempty with h | ⟨γ0, hγ0⟩
      · rw [h, Finset.sum_empty, norm_zero]; positivity
      obtain ⟨⟨γ', hγ'F, hγ'⟩, -, hγG⟩ := hC' γ0 hγ0
      have hlt : N ^ (1 - ε) < (q : ℝ) * 2 ^ (k + 1) :=
        lt_of_lt_of_le (hγ' ▸ hF γ' hγ'F) hγG
      have hNG := N_div_le_rpow hN hlt
      refine (blockT_le hq hσ hll hdi C' hG (fun γ hγ => (hC' γ hγ).2) N s (by linarith) hs
        a).trans ?_
      have hf : 2 + 16 * Real.pi * N / ((q : ℝ) * 2 ^ (k + 1)) ≤ A := by
        rw [hA, mul_div_assoc]
        nlinarith [Real.pi_pos]
      gcongr)
  refine hS.trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have := hC q hq N s (by linarith) hs S
  calc A * (∑ k ∈ S, blockMaj q N s ((q : ℝ) * 2 ^ (k + 1))) * l2sq N a
      ≤ A * (C * (s * N) ^ (1 + δ) / q) * l2sq N a := by gcongr
    _ = _ := by rw [hA]; ring

end Goldbach1745928.V7.Spectral.L8
