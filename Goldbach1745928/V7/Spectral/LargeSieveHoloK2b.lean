import Goldbach1745928.V7.Spectral.LargeSieveHoloK2
import Goldbach1745928.V7.Spectral.LargeSieveHoloExp

/-!
# Holomorphic strong large sieve, K2b: medium moduli, amplitude `x` (owner: yuju)

`expXBlock_le`: for moduli `N^{1-δ} < γ ≤ 64πN`, the kernel `x e^{isθx}` (`x = 4π√|mn|/γ`)
costs `C μ N^{1+2δ} ‖a‖²`: per block `expBlockX` gives `(8π/G)·expMaj·‖a√·‖² ≤ 16π N^δ expMaj ‖a‖²`
(`G ≥ N^{1-δ}`), summed as in spec1's `expBlock_le`.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

lemma l2sq_sqrt_le (N : ℝ) (hN : 0 ≤ N) (a : ℕ → ℂ) :
    l2sq N (fun n => a n * ((Real.sqrt n : ℝ) : ℂ)) ≤ 2 * N * l2sq N a := by
  unfold l2sq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  have : (n : ℝ) ≤ 2 * N := by
    simp only [dyadic, Finset.mem_Ioc] at hn
    exact (Nat.cast_le.2 hn.2).trans (Nat.floor_le (by linarith))
  have := sq_nonneg ‖a n‖
  nlinarith

theorem expXBlock_le (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N →
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ s : ℝ, |s| ≤ 1 → ∀ a : ℕ → ℂ,
      ∀ F : Finset (modulusSet q σ σ),
        (∀ γ ∈ F, N ^ (1 - δ) < (γ : ℝ) ∧ (γ : ℝ) ≤ 64 * Real.pi * N) →
        ‖∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
            ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
              (((4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) : ℝ) : ℂ) * expW s θ m n γ)‖ ≤
          C * μ * N ^ (1 + 2 * δ) * l2sq N a := by
  obtain ⟨C, hC0, hC⟩ := expMaj_sum_le δ hδ hδ1
  refine ⟨16 * Real.pi * C, by positivity, fun q σ μ hc N hN θ hθ hθ1 s hs a F hF => ?_⟩
  have hN0 : 0 < N := by linarith
  obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
  rw [lichtmanCusp_mu hc]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  classical
  set g : ℝ → ℂ := fun γ => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
    ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
      (((4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) : ℝ) : ℂ) * expW s θ m n γ) with hg
  set F' : Finset ℝ := F.map (Function.Embedding.subtype _)
  have e1 : ∑ γ ∈ F, g γ = ∑ γ ∈ F', g γ := by rw [Finset.sum_map]; rfl
  have hF' : ∀ γ ∈ F', γ ∈ modulusSet q σ σ ∧ γ ≤ 64 * Real.pi * N ∧ N ^ (1 - δ) < γ := by
    intro γ hγ
    obtain ⟨γ', hγ'F, rfl⟩ := Finset.mem_map.mp hγ
    exact ⟨γ'.2, (hF γ' hγ'F).2, (hF γ' hγ'F).1⟩
  set kf : ℝ → ℕ := fun γ => Nat.log 2 ⌊γ / q⌋₊
  change ‖∑ γ ∈ F, g γ‖ ≤ _
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (t := F'.image kf)
    (fun γ hγ => Finset.mem_image_of_mem kf hγ)]
  refine (norm_sum_le _ _).trans ?_
  have hblk : ∀ k ∈ F'.image kf, ‖∑ γ ∈ F' with kf γ = k, g γ‖ ≤
      16 * Real.pi * N ^ δ * (expMaj q N θ ((q : ℝ) * 2 ^ (k + 1)) * l2sq N a) := by
    intro k hk
    set G := (q : ℝ) * 2 ^ (k + 1) with hGdef
    have hG : 0 < G := by positivity
    have hGN : N ^ (1 - δ) ≤ G := by
      obtain ⟨γ, hγF, rfl⟩ := Finset.mem_image.mp hk
      have hd := modulus_dyadic hq hll (hF' γ hγF).1
      exact ((hF' γ hγF).2.2.trans_le hd.2).le
    have hb := expBlockX hq hσ hll hdi ({γ ∈ F' | kf γ = k}) hG (by
      intro γ hγ
      rw [Finset.mem_filter] at hγ
      obtain ⟨hγF, hk⟩ := hγ
      have hd := modulus_dyadic hq hll (hF' γ hγF).1
      simp only [kf] at hk
      rw [hk] at hd
      constructor
      · rw [hGdef, pow_succ]; linarith
      · exact hd.2) N θ s hN hθ hs a
    refine hb.trans ?_
    have hEm : 0 ≤ expMaj q N θ G := by
      unfold expMaj; have := Real.pi_pos
      have : 0 ≤ lsLam q G := by unfold lsLam; positivity
      positivity
    have hl2 := l2sq_sqrt_le N hN0.le a
    have hNG : 8 * Real.pi / G * (2 * N) ≤ 16 * Real.pi * N ^ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hG]
      have : N = N ^ δ * N ^ (1 - δ) := by
        rw [← Real.rpow_add hN0]; simp
      have hp : 0 ≤ N ^ δ := by positivity
      calc 8 * Real.pi * (2 * N) = 16 * Real.pi * N ^ δ * N ^ (1 - δ) := by
            rw [mul_assoc (16 * Real.pi) (N ^ δ), ← this]; ring
        _ ≤ 16 * Real.pi * N ^ δ * G := by gcongr
    calc 8 * Real.pi / G * expMaj q N θ G * l2sq N (fun n => a n * ((Real.sqrt n : ℝ) : ℂ))
        ≤ 8 * Real.pi / G * expMaj q N θ G * (2 * N * l2sq N a) := by gcongr
      _ = (8 * Real.pi / G * (2 * N)) * (expMaj q N θ G * l2sq N a) := by ring
      _ ≤ _ := by
          have : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
          gcongr
  have hS : ∀ k ∈ F'.image kf, (q : ℝ) * 2 ^ (k + 1) ≤ 128 * Real.pi * N := by
    intro k hk
    obtain ⟨γ, hγF, rfl⟩ := Finset.mem_image.mp hk
    have hd := modulus_dyadic hq hll (hF' γ hγF).1
    have := (hF' γ hγF).2.1
    rw [pow_succ]; linarith [hd.1]
  refine (Finset.sum_le_sum hblk).trans ?_
  rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
  have hs := hC q hq N θ hN hθ hθ1 _ hS
  have hNd : N ^ δ * N ^ (1 + δ) = N ^ (1 + 2 * δ) := by rw [← Real.rpow_add hN0]; ring_nf
  calc 16 * Real.pi * N ^ δ * ((∑ k ∈ F'.image kf, expMaj q N θ ((q : ℝ) * 2 ^ (k + 1))) * l2sq N a)
      ≤ 16 * Real.pi * N ^ δ * (C * N ^ (1 + δ) / q * l2sq N a) := by gcongr
    _ = 16 * Real.pi * C * (1 / q) * (N ^ δ * N ^ (1 + δ)) * l2sq N a := by ring
    _ = _ := by rw [hNd]

end Goldbach1745928.V7.Spectral
