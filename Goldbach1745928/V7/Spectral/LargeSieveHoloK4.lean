import Goldbach1745928.V7.Spectral.LargeSieveHoloG
import Goldbach1745928.V7.Spectral.LargeSieveHolo

/-!
# Holomorphic strong large sieve, K4: the weight-by-weight bound (owner: yuju)

`holoKer_bilin_perk`: `‖B(holoKer)‖ ≤ 18e C K² (1 + μN^{1+δ}) ‖a‖²` from `holoBilin_le` for each
weight; this is the strong bound when `N` is bounded (used for `N < N₀`).
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

lemma kloostermanBilin_const_mul (q : ℕ) (σ : SL2R) (N : ℝ) (a : ℕ → ℂ) (c : ℂ) (φ : ℝ → ℂ)
    (hs : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N, Summable (fun γ : modulusSet q σ σ =>
      (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
        φ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ))) :
    kloostermanBilin q σ N a (fun x => c * φ x) = c * kloostermanBilin q σ N a φ := by
  have := kloostermanBilin_finsetSum q σ N a {0} (fun _ => c) (fun _ => φ)
    (fun m hm n hn _ _ => hs m hm n hn)
  simpa using this

lemma holoWt_sum_le (K : ℝ) (hK1 : 1 ≤ K) (n : ℕ)
    (hn : (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1) :
    ∑ k ∈ holoS n, holoWt K k * ((k - 1 : ℕ) : ℝ) ≤ 18 * Real.exp 1 * K ^ 2 := by
  have hK0 : 0 < K := by linarith
  refine (holoWt_sum K hK0 n hn).trans ?_
  have hr := one_sub_r_sq K hK1
  have hp : (2 / (3 * K)) ^ 2 ≤ (1 - Real.exp (-1 / K) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hr 2
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hp)]
  calc 8 * Real.exp 1 = 18 * Real.exp 1 * K ^ 2 * (2 / (3 * K)) ^ 2 := by field_simp; ring
    _ ≤ _ := by gcongr

theorem holoKer_bilin_perk (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ n : ℕ, (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1 →
      ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      (∀ k ∈ holoS n, ∀ m n : ℕ, 0 < m → 0 < n → Summable (fun γ : modulusSet q σ σ =>
          (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
            besselJ ((k : ℂ) - 1) (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ))) →
        ‖kloostermanBilin q σ N a (holoKer (holoS n) (holoWt K))‖ ≤
          C * K ^ 2 * (1 + μ * N ^ (1 + δ)) * l2sq N a := by
  obtain ⟨C, hC0, hC⟩ := holoBilin_le δ hδ hδ1
  refine ⟨18 * Real.exp 1 * C, by positivity, fun q σ μ hc K hK1 n hn N hN a hsum => ?_⟩
  have hμ0 : 0 ≤ μ := by rw [lichtmanCusp_mu hc]; positivity
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  have hX : 0 ≤ (1 + μ * N ^ (1 + δ)) * l2sq N a := by
    have hN0 : 0 < N := by linarith
    have : 0 ≤ μ * N ^ (1 + δ) := by positivity
    positivity
  have hs : ∀ m ∈ dyadic N, ∀ n' ∈ dyadic N, ∀ k ∈ holoS n, Summable (fun γ : modulusSet q σ σ =>
      (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n' γ *
        (fun x => (-1 : ℂ) ^ (k / 2) * besselJ ((k : ℂ) - 1) x)
          (4 * Real.pi * Real.sqrt (|(m : ℝ) * n'|) / γ)) := by
    intro m hm n' hn' k hk
    refine ((hsum k hk m n' (mem_dyadic_pos hm) (mem_dyadic_pos hn')).mul_left
      ((-1 : ℂ) ^ (k / 2))).congr fun γ => ?_
    ring
  have hE : kloostermanBilin q σ N a (holoKer (holoS n) (holoWt K)) = ∑ k ∈ holoS n,
      (((holoWt K k * ((k - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
        ((-1 : ℂ) ^ (k / 2) * kloostermanBilin q σ N a (besselJ ((k : ℂ) - 1))) := by
    have h1 := kloostermanBilin_finsetSum q σ N a (holoS n)
      (fun k => (((holoWt K k * ((k - 1 : ℕ) : ℝ)) : ℝ) : ℂ))
      (fun k x => (-1 : ℂ) ^ (k / 2) * besselJ ((k : ℂ) - 1) x) hs
    refine h1.trans (Finset.sum_congr rfl fun k hk => ?_)
    congr 1
    exact kloostermanBilin_const_mul q σ N a ((-1 : ℂ) ^ (k / 2)) (besselJ ((k : ℂ) - 1))
      fun m hm n' hn' => hsum k hk m n' (mem_dyadic_pos hm) (mem_dyadic_pos hn')
  rw [hE]
  refine (norm_sum_le _ _).trans ?_
  have hb : ∀ k ∈ holoS n, ‖(((holoWt K k * ((k - 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
      ((-1 : ℂ) ^ (k / 2) * kloostermanBilin q σ N a (besselJ ((k : ℂ) - 1)))‖ ≤
      holoWt K k * ((k - 1 : ℕ) : ℝ) * (C * (1 + μ * N ^ (1 + δ)) * l2sq N a) := by
    intro k hk
    have hk2 := holoS_spec n k hk
    rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (holoWt_nonneg K k) (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hC q σ μ hc k hk2.1 hk2.2 N hN a fun m n' hm hn' =>
      hsum k hk m n' hm hn') (mul_nonneg (holoWt_nonneg K k) (Nat.cast_nonneg _))
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.sum_mul]
  calc _ ≤ 18 * Real.exp 1 * K ^ 2 * (C * (1 + μ * N ^ (1 + δ)) * l2sq N a) :=
        mul_le_mul_of_nonneg_right (holoWt_sum_le K hK1 n hn) (by positivity)
    _ = _ := by ring

end Goldbach1745928.V7.Spectral
