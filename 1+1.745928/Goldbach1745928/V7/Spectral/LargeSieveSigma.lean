import Goldbach1745928.V7.Spectral.LargeSieveSigmaBlock
import Goldbach1745928.V7.Spectral.LargeSieveSigmaSum

/-!
# The Kloosterman form with weight `cos(4π√(mn)θ/γ) − 1` (owner: spec1)

`‖∑_{m,n∼N} ā_m a_n ∑_γ γ⁻¹ S(m,n;γ)(cos(4π√(mn)θ/γ) − 1)‖ ≤ C_δ μ (θN)^{1+δ} ‖a‖²`,
by dyadic γ-blocks `[q2^k, q2^{k+1})` and `blockA` / `blockB`.
-/

noncomputable section

open Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

lemma norm_cosW_le' (θ : ℝ) (m n : ℤ) (γ : ℝ) :
    ‖cosW θ m n γ‖ ≤ (4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ * θ) ^ 2 / 2 := by
  unfold cosW
  rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    abs_of_nonneg (by linarith [Real.cos_le_one (4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ * θ)])]
  linarith [Real.one_sub_sq_div_two_le_cos (x := 4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ * θ)]

/-- Each `(m,n)` series converges absolutely. -/
lemma summable_cos_term {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (θ : ℝ) (m n : ℤ) :
    Summable (fun γ : modulusSet q σ σ => (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) *
      kloostermanSum q σ σ m n γ * cosW θ m n γ) := by
  set c := (4 * Real.pi * Real.sqrt |(m : ℝ) * n| * θ) ^ 2
  refine Summable.of_norm_bounded ((summable_modulus_inv_sq hq hll).mul_left c) fun γ => ?_
  obtain ⟨z, hz1, hz⟩ := modulus_eq_mul hll γ.2
  have hγ1 : (1 : ℝ) ≤ γ := by
    rw [hz]; have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    have : (1 : ℝ) ≤ z := by exact_mod_cast hz1
    nlinarith
  have hγ0 : (0 : ℝ) < γ := by linarith
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hS := norm_kloostermanSum_le_succ hσ hdi m n hγ0
  have hW := norm_cosW_le' θ m n γ
  have e : (4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ * θ) ^ 2 / 2 = c / (2 * (γ : ℝ) ^ 2) := by
    simp only [c]; field_simp
  rw [e] at hW
  calc 1 / (γ : ℝ) * ‖kloostermanSum q σ σ m n γ‖ * ‖cosW θ m n γ‖
      ≤ 1 / (γ : ℝ) * ((γ : ℝ) + 1) * (c / (2 * (γ : ℝ) ^ 2)) := by gcongr
    _ ≤ c * (1 / (γ : ℝ) ^ 2) := by
      have hc : 0 ≤ c := by positivity
      rw [show 1 / (γ : ℝ) * ((γ : ℝ) + 1) * (c / (2 * (γ : ℝ) ^ 2)) =
        c * (1 / (γ : ℝ) ^ 2) * (((γ : ℝ) + 1) / (2 * γ)) by field_simp]
      have : ((γ : ℝ) + 1) / (2 * γ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have : 0 ≤ c * (1 / (γ : ℝ) ^ 2) := by positivity
      nlinarith

lemma blockMaj_mono (q : ℕ) (N : ℝ) (hN : 0 ≤ N) {θ θ' : ℝ} (hθ : 0 ≤ θ) (h : θ ≤ θ')
    {G : ℝ} (hG : 0 < G) : blockMaj q N θ G ≤ blockMaj q N θ' G := by
  unfold blockMaj
  have hpi := Real.pi_pos
  have hlam : 0 ≤ lsLam q G := by unfold lsLam; positivity
  have hX : 16 * Real.pi * θ * N ≤ 16 * Real.pi * θ' * N := by gcongr
  have hX0 : 0 ≤ 16 * Real.pi * θ * N := by positivity
  have hmin : min 1 (16 * Real.pi * θ * N / G) ≤ min 1 (16 * Real.pi * θ' * N / G) :=
    min_le_min_left _ (div_le_div_of_nonneg_right hX hG.le)
  have hm0 : 0 ≤ min 1 (16 * Real.pi * θ * N / G) := le_min zero_le_one (by positivity)
  have hθ' : 0 ≤ θ' := hθ.trans h
  gcongr

theorem sigma_bound_gen (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N →
      ∀ θ : ℝ, 0 < θ → ∀ a : ℕ → ℂ,
        ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
            ∑' γ : modulusSet q σ σ, (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) *
              kloostermanSum q σ σ m n γ * cosW θ m n γ‖ ≤
          Cσ * μ * (max θ 1 * N) ^ (1 + δ) * l2sq N a := by
  obtain ⟨C, hC0, hC⟩ := block_sum_le δ hδ hδ1
  refine ⟨C, hC0, fun q σ μ hc N hN θ hθ a => ?_⟩
  obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
  rw [lichtmanCusp_mu hc]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set g : ℝ → ℂ := fun γ => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
    ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * cosW θ m n γ) with hg
  have hsm := fun (m n : ℕ) => summable_cos_term hq hσ hll hdi θ m n
  have hswap : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
      ∑' γ : modulusSet q σ σ, (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) *
        kloostermanSum q σ σ m n γ * cosW θ m n γ = ∑' γ : modulusSet q σ σ, g γ := by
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
  set B := C * (max θ 1 * N) ^ (1 + δ) / q * l2sq N a
  have hfin : ∀ F : Finset (modulusSet q σ σ), ‖∑ γ ∈ F, g γ‖ ≤ B := by
    intro F
    classical
    set F' : Finset ℝ := F.map (Function.Embedding.subtype _)
    have e1 : ∑ γ ∈ F, g γ = ∑ γ ∈ F', g γ := by rw [Finset.sum_map]; rfl
    set kf : ℝ → ℕ := fun γ => Nat.log 2 ⌊γ / q⌋₊
    rw [e1, ← Finset.sum_fiberwise_of_maps_to (t := F'.image kf)
      (fun γ hγ => Finset.mem_image_of_mem kf hγ)]
    refine (norm_sum_le _ _).trans ?_
    have hblk : ∀ k ∈ F'.image kf, ‖∑ γ ∈ F' with kf γ = k, g γ‖ ≤
        blockMaj q N θ ((q : ℝ) * 2 ^ (k + 1)) * l2sq N a := by
      intro k _
      refine block_le hq hσ hll hdi _ (by positivity) ?_ N θ hN hθ a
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
    refine (Finset.sum_le_sum hblk).trans ?_
    rw [← Finset.sum_mul]
    have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
    refine mul_le_mul_of_nonneg_right ?_ hl
    refine (Finset.sum_le_sum fun k _ => blockMaj_mono q N (by linarith) hθ.le
      (le_max_left θ 1) (by positivity)).trans ?_
    exact hC q hq N (max θ 1) hN (le_max_right θ 1) _
  have hlim := hgs.hasSum.norm
  have := le_of_tendsto' hlim hfin
  refine this.trans (le_of_eq ?_)
  simp only [B]; ring

theorem ls_sigma_bound (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ Cσ : ℝ, 0 ≤ Cσ ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N →
      ∀ θ : ℝ, 1 ≤ θ → ∀ a : ℕ → ℂ,
        ‖∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
            ∑' γ : modulusSet q σ σ, (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) *
              kloostermanSum q σ σ m n γ * cosW θ m n γ‖ ≤
          Cσ * μ * (θ * N) ^ (1 + δ) * l2sq N a := by
  obtain ⟨C, hC0, hC⟩ := sigma_bound_gen δ hδ hδ1
  refine ⟨C, hC0, fun q σ μ hc N hN θ hθ a => ?_⟩
  have h := hC q σ μ hc N hN θ (by linarith) a
  rwa [max_eq_left hθ] at h

end Goldbach1745928.V7.Spectral
