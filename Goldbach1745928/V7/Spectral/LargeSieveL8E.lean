import Goldbach1745928.V7.Spectral.LargeSieveL8D
import Goldbach1745928.V7.Spectral.LargeSieveSigma

/-!
# L8e: summing γ-blocks (generic), restricted moduli

`tsum_blocks_le`: a summable series over `modulusSet` whose sums over every finite subset of
the dyadic block `[G_k/2, G_k]`, `G_k = q 2^{k+1}`, are `≤ b k`, has `‖∑'‖ ≤ B` as soon as
every finite partial sum of `b` is `≤ B`.
-/

noncomputable section

open Finset ComplexConjugate AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Spectral

theorem tsum_blocks_le {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hll : LowerLeftDvd q σ) (g : ℝ → ℂ)
    (hgs : Summable (fun γ : modulusSet q σ σ => g γ)) (b : ℕ → ℝ)
    (hb : ∀ k : ℕ, ∀ C : Finset ℝ, (∀ γ ∈ C, (q : ℝ) * 2 ^ (k + 1) / 2 ≤ γ ∧
      γ ≤ (q : ℝ) * 2 ^ (k + 1)) → ‖∑ γ ∈ C, g γ‖ ≤ b k)
    (B : ℝ) (hB : ∀ S : Finset ℕ, ∑ k ∈ S, b k ≤ B) :
    ‖∑' γ : modulusSet q σ σ, g γ‖ ≤ B := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hfin : ∀ F : Finset (modulusSet q σ σ), ‖∑ γ ∈ F, g γ‖ ≤ B := by
    intro F
    classical
    set F' : Finset ℝ := F.map (Function.Embedding.subtype _)
    have e1 : ∑ γ ∈ F, g γ = ∑ γ ∈ F', g γ := by rw [Finset.sum_map]; rfl
    set kf : ℝ → ℕ := fun γ => Nat.log 2 ⌊γ / q⌋₊
    rw [e1, ← Finset.sum_fiberwise_of_maps_to (t := F'.image kf)
      (fun γ hγ => Finset.mem_image_of_mem kf hγ)]
    refine (norm_sum_le _ _).trans ?_
    have hblk : ∀ k ∈ F'.image kf, ‖∑ γ ∈ F' with kf γ = k, g γ‖ ≤ b k := by
      intro k _
      refine hb k _ ?_
      intro γ hγ
      rw [Finset.mem_filter] at hγ
      obtain ⟨hγF, hk⟩ := hγ
      obtain ⟨γ', hγ'F, rfl⟩ := Finset.mem_map.mp hγF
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
    exact (Finset.sum_le_sum hblk).trans (hB _)
  exact le_of_tendsto' hgs.hasSum.norm hfin

/-- The restricted difference term. -/
def dTerm (q : ℕ) (σ : SL2R) (T θ : ℝ) (m n : ℤ) (γ : ℝ) : ℂ :=
  if T < γ then (((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
    (cosW θ m n γ - cosW 1 m n γ) else 0

lemma summable_dTerm {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (T θ : ℝ) (m n : ℤ) :
    Summable (fun γ : modulusSet q σ σ => dTerm q σ T θ m n γ) := by
  have h1 := (summable_cos_term hq hσ hll hdi θ m n).norm
  have h2 := (summable_cos_term hq hσ hll hdi 1 m n).norm
  refine Summable.of_norm_bounded (h1.add h2) fun γ => ?_
  unfold dTerm
  split_ifs
  · rw [mul_sub]; exact norm_sub_le _ _
  · rw [norm_zero]; positivity

/-- **Restricted difference sum** (`γ > T`, `1 ≤ θ ≤ 2`). -/
theorem sigmaD_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N → ∀ T : ℝ, 0 < T →
      ∀ θ : ℝ, 1 ≤ θ → θ ≤ 2 → ∀ a : ℕ → ℂ,
        ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
            ∑' γ : modulusSet q σ σ, dTerm q σ T θ m n γ‖ ≤
          (θ - 1) * (1 + 16 * Real.pi * N / T) * (C * μ * (2 * N) ^ (1 + δ)) * l2sq N a := by
  obtain ⟨C, hC0, hC⟩ := block_sum_le δ hδ hδ1
  refine ⟨C, hC0, fun q σ μ hc N hN T hT θ hθ1 hθ2 a => ?_⟩
  obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
  rw [lichtmanCusp_mu hc]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hN0 : 0 < N := by linarith
  set g : ℝ → ℂ := fun γ => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
    dTerm q σ T θ m n γ with hg
  have hsm := fun (m n : ℕ) => summable_dTerm hq hσ hll hdi T θ m n
  have hswap : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ∑' γ : modulusSet q σ σ, dTerm q σ T θ m n γ = ∑' γ : modulusSet q σ σ, g γ := by
    simp only [hg]
    symm
    rw [Summable.tsum_finsetSum fun m _ => summable_sum fun n _ => (hsm m n).mul_left _]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Summable.tsum_finsetSum fun n _ => (hsm m n).mul_left _]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [tsum_mul_left]
  rw [hswap]
  have hgs : Summable (fun γ : modulusSet q σ σ => g γ) :=
    summable_sum fun m _ => summable_sum fun n _ => (hsm m n).mul_left _
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
  have hθ0 : 0 ≤ θ - 1 := by linarith
  have hTf : 0 ≤ 1 + 16 * Real.pi * N / T := by positivity
  refine tsum_blocks_le hq hll g hgs
    (fun k => (θ - 1) * (1 + 16 * Real.pi * N / T) * blockMaj q N 2 ((q : ℝ) * 2 ^ (k + 1)) *
      l2sq N a) ?_ _ ?_
  · intro k C' hC'
    classical
    set G : ℝ := (q : ℝ) * 2 ^ (k + 1)
    have hG : 0 < G := by positivity
    have e : ∑ γ ∈ C', g γ = ∑ γ ∈ C'.filter (fun γ => T < γ), ∑ m ∈ dyadic N,
        ∑ n ∈ dyadic N, conj (a m) * a n * ((((1 : ℝ) / γ : ℝ) : ℂ) *
          kloostermanSum q σ σ m n γ * (cosW θ m n γ - cosW 1 m n γ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [hg, dTerm]
      split_ifs <;> simp
    rw [e]
    have hB0 : 0 ≤ blockMaj q N 2 G := by
      have : 0 ≤ lsLam q G := by unfold lsLam; positivity
      unfold blockMaj
      have : 0 ≤ min 1 ((16 * Real.pi * 2 * N) / G) := le_min zero_le_one (by positivity)
      positivity
    rcases (C'.filter (fun γ => T < γ)).eq_empty_or_nonempty with h0 | ⟨γ0, hγ0⟩
    · rw [h0, Finset.sum_empty, norm_zero]; positivity
    · have hTG : T < G := by
        rw [Finset.mem_filter] at hγ0
        exact lt_of_lt_of_le hγ0.2 (hC' γ0 hγ0.1).2
      have hb := blockD_le hq hσ hll hdi (C'.filter (fun γ => T < γ)) hG
        (fun γ hγ => hC' γ (Finset.mem_filter.mp hγ).1) N θ hN hθ1 hθ2 a
      refine hb.trans ?_
      have : 16 * Real.pi * N / G ≤ 16 * Real.pi * N / T :=
        div_le_div_of_nonneg_left (by positivity) hT hTG.le
      have : (1 + 16 * Real.pi * N / G) * blockMaj q N 2 G ≤
          (1 + 16 * Real.pi * N / T) * blockMaj q N 2 G := by gcongr
      calc (θ - 1) * ((1 + 16 * Real.pi * N / G) * blockMaj q N 2 G) * l2sq N a
          ≤ (θ - 1) * ((1 + 16 * Real.pi * N / T) * blockMaj q N 2 G) * l2sq N a := by gcongr
        _ = _ := by ring
  · intro S
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h := hC q hq N 2 hN (by norm_num) S
    calc (θ - 1) * (1 + 16 * Real.pi * N / T) *
          (∑ k ∈ S, blockMaj q N 2 ((q : ℝ) * 2 ^ (k + 1))) * l2sq N a
        ≤ (θ - 1) * (1 + 16 * Real.pi * N / T) * (C * (2 * N) ^ (1 + δ) / q) * l2sq N a := by
          gcongr
      _ = _ := by ring

end Goldbach1745928.V7.Spectral
