import Goldbach1745928.V7.Spectral.LargeSieveHoloRemSum
import Goldbach1745928.V7.Spectral.LargeSieveHoloTail

/-!
# Holomorphic strong large sieve, K3: decaying remainder blocks (owner: yuju)

Copy of spec1's `remBlock1` / `remBlock_proved` (LargeSieveHoloRemBlock/RemSum) for `ℓ ≥ 2`,
with the extra factor `(1/2)^(ℓ-2)`: for `Y ≤ 1`, `(Y/2)^(2k+ℓ) ≤ (Y/2)^2 (1/2)^(ℓ-2)`.
This lets the weighted sum over `k` of the holomorphic kernel converge without a `K²` loss.
-/

noncomputable section

open Complex Finset ComplexConjugate AnalyticNumberTheory.LargeSieve

namespace Goldbach1745928.V7.Spectral

open HoloRem

lemma coef_boundD (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (Z : ℝ) (hZ0 : 0 ≤ Z) (hZ : Z ≤ 1 / 2) (k : ℕ) :
    (if ℓ = 1 ∧ k = 0 then 0 else 1) * (Z ^ (2 * k + ℓ) /
      ((k.factorial : ℝ) * ((k + ℓ).factorial : ℝ))) ≤
      (1 / 2) ^ (ℓ - 2) * (Z ^ 2 * (1 / 2) ^ k) := by
  have hne : ¬ (ℓ = 1 ∧ k = 0) := fun h => by omega
  rw [if_neg hne, one_mul]
  have hp : Z ^ (2 * k + ℓ) ≤ Z ^ 2 * (1 / 2) ^ (ℓ - 2) := by
    have e : 2 * k + ℓ = 2 + (ℓ - 2) + 2 * k := by omega
    rw [e, pow_add, pow_add]
    have h1 : Z ^ (ℓ - 2) ≤ (1 / 2) ^ (ℓ - 2) := pow_le_pow_left₀ hZ0 hZ _
    have h2 : Z ^ (2 * k) ≤ 1 := pow_le_one₀ hZ0 (by linarith)
    have h3 : 0 ≤ Z ^ 2 := by positivity
    calc Z ^ 2 * Z ^ (ℓ - 2) * Z ^ (2 * k) ≤ Z ^ 2 * Z ^ (ℓ - 2) * 1 := by
          gcongr
      _ ≤ Z ^ 2 * (1 / 2) ^ (ℓ - 2) := by rw [mul_one]; gcongr
  have hf : 2 ^ k ≤ k.factorial * (k + ℓ).factorial := by
    have h1 := two_pow_le_factorial_succ k
    have h2 : (k + 1).factorial ≤ (k + ℓ).factorial := Nat.factorial_le (by omega)
    have h3 : 1 ≤ k.factorial := Nat.factorial_pos k
    nlinarith
  have hf' : (2 : ℝ) ^ k ≤ (k.factorial : ℝ) * ((k + ℓ).factorial : ℝ) := by exact_mod_cast hf
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  calc Z ^ (2 * k + ℓ) / ((k.factorial : ℝ) * ((k + ℓ).factorial : ℝ))
      ≤ Z ^ 2 * (1 / 2) ^ (ℓ - 2) / ((k.factorial : ℝ) * ((k + ℓ).factorial : ℝ)) := by gcongr
    _ ≤ Z ^ 2 * (1 / 2) ^ (ℓ - 2) / 2 ^ k := by gcongr
    _ = _ := by rw [one_div_pow (n := k)]; field_simp

/-- **One dyadic block**, decaying in `ℓ ≥ 2`, `16πN ≤ G`. -/
theorem remBlock1D {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ)
    (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ) (C : Finset ℝ) {G : ℝ} (hG : 0 < G)
    (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (N : ℝ) (hN : 1 / 2 ≤ N) (hNG : 16 * Real.pi * N ≤ G)
    (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (a : ℕ → ℂ) :
    ‖∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * remW ℓ m n γ)‖ ≤
      (1 / 2) ^ (ℓ - 2) * remMaj q N G * l2sq N a := by
  have hN0 : 0 ≤ N := by linarith
  have hN0' : 0 < N := by linarith
  set M : ℤ := (⌊N⌋₊ : ℤ)
  set L : ℕ := ⌊2 * N⌋₊ - ⌊N⌋₊
  set α : ℤ → ℂ := fun z => conj (a z.toNat)
  set β : ℤ → ℂ := fun z => a z.toNat
  set I := Finset.Icc (M + 1) (M + L)
  have hle : ⌊N⌋₊ ≤ ⌊2 * N⌋₊ := Nat.floor_le_floor (by linarith)
  have hML : (M : ℝ) + L = ⌊2 * N⌋₊ := by
    simp only [M, L]; push_cast [Nat.cast_sub hle]; ring
  have hI2 : (M : ℝ) + L ≤ 2 * N := by rw [hML]; exact Nat.floor_le (by linarith)
  have hL3 : (L : ℝ) ≤ 3 * N := by
    have h1 : (M : ℝ) + 1 > N := by simp only [M]; push_cast; exact Nat.lt_floor_add_one N
    linarith
  have hIm : ∀ m ∈ I, 0 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * N := by
    intro m hm
    simp only [I, Finset.mem_Icc] at hm
    have h1 : (M : ℝ) + 1 ≤ m := by exact_mod_cast hm.1
    have h2 : (m : ℝ) ≤ M + L := by exact_mod_cast hm.2
    have : (0 : ℝ) ≤ M := by simp only [M]; positivity
    constructor <;> linarith
  have hconv : ∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * remW ℓ m n γ) =
      ∑ γ ∈ C, (((1 : ℝ) / γ : ℝ) : ℂ) * ∑ m ∈ I, ∑ n ∈ I,
        α m * β n * kloostermanSum q σ σ m n γ * remW ℓ m n γ := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    have e1 := sum_dyadic_eq N hN0 (fun z => ∑ n ∈ dyadic N, α z * β n *
      ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z n γ * remW ℓ z n γ))
    have e2 : ∀ z : ℤ, ∑ n ∈ dyadic N, α z * β n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z n γ * remW ℓ z n γ) =
        ∑ w ∈ I, α z * β w *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z w γ * remW ℓ z w γ) := fun z =>
      sum_dyadic_eq N hN0 (fun w => α z * β w *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ z w γ * remW ℓ z w γ))
    simp only [α, β, Int.toNat_natCast] at e1 e2
    rw [e1]
    simp only [α, β] at e2 ⊢
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [e2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  rw [hconv]
  have hl2 : l2I M L α * l2I M L β = l2sq N a := by
    rw [l2sq_eq N hN0 a]
    simp only [α, l2I_conj]
    ring
  rw [← hl2]
  have hl0 := l2I_nonneg M L α
  have hl0' := l2I_nonneg M L β
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hlam : 0 ≤ lsLam q G := by unfold lsLam; positivity
  set Y := 16 * Real.pi * N / G with hYdef
  have hY0 : 0 ≤ Y := by positivity
  have hY1 : Y ≤ 1 := by rw [hYdef, div_le_one hG]; exact hNG
  have hZ0 : 0 ≤ Y / 2 := by positivity
  have hZ1 : Y / 2 ≤ 1 / 2 := by linarith
  set c : ℕ → ℝ := fun k => (if ℓ = 1 ∧ k = 0 then 0 else 1) * ((Y / 2) ^ (2 * k + ℓ) /
      ((k.factorial : ℝ) * ((k + ℓ).factorial : ℝ))) with hcdef
  have hc0 : ∀ k, 0 ≤ c k := fun k => by
    simp only [c]; split_ifs <;> positivity
  set ρ : ℝ := (1 / 2) ^ (ℓ - 2) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hcle : ∀ k, c k ≤ ρ * ((Y / 2) ^ 2 * (1 / 2) ^ k) := coef_boundD ℓ hℓ (Y / 2) hZ0 hZ1
  have hgs : Summable (fun k : ℕ => ρ * ((Y / 2) ^ 2 * (1 / 2 : ℝ) ^ k)) :=
    (summable_geometric_two.mul_left _).mul_left _
  have hc : Summable c := Summable.of_nonneg_of_le hc0 hcle hgs
  have hcs : ∑' k, c k ≤ ρ * (Y ^ 2 / 2) := by
    calc ∑' k, c k ≤ ∑' k : ℕ, ρ * ((Y / 2) ^ 2 * (1 / 2 : ℝ) ^ k) := hc.tsum_le_tsum hcle hgs
      _ = ρ * (Y ^ 2 / 2) := by rw [tsum_mul_left, tsum_mul_left, tsum_geometric_two]; ring
  have hW : (0 : ℝ) ≤ 2 / G := by positivity
  have key := bilinKl_series hq hσ hll hdi C (fun γ hγ => (hC γ hγ).2) M M L L α β
    (fun γ => (((1 : ℝ) / γ : ℝ) : ℂ)) (2 / G) hW
    (fun γ hγ => by
      obtain ⟨h1, -⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_div_iff₀ hγ0 hG]
      linarith)
    c hc0 hc
    (fun k m => (((Real.sqrt ((m : ℝ) / (2 * N))) ^ (2 * k + ℓ) : ℝ) : ℂ))
    (fun k n => (((Real.sqrt ((n : ℝ) / (2 * N))) ^ (2 * k + ℓ) : ℝ) : ℂ))
    (fun k γ => ((((-1) ^ k * (G / (2 * γ)) ^ (2 * k + ℓ)) : ℝ) : ℂ))
    (fun k m hm => by
      obtain ⟨h0, h1⟩ := hIm m hm
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine pow_le_one₀ (by positivity) ?_
      rw [Real.sqrt_le_one]
      rw [div_le_one (by positivity)]; exact h1)
    (fun k n hn => by
      obtain ⟨h0, h1⟩ := hIm n hn
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine pow_le_one₀ (by positivity) ?_
      rw [Real.sqrt_le_one]
      rw [div_le_one (by positivity)]; exact h1)
    (fun k γ hγ => by
      obtain ⟨h1, h2⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (by positivity) (by rw [div_le_one (by positivity)]; linarith))
    (remW ℓ)
    (fun γ hγ m hm n hn => by
      obtain ⟨h1, -⟩ := hC γ hγ
      have hγ0 : 0 < γ := by linarith
      exact remW_hasSum ℓ hN0' hG hγ0 (hIm m hm).1 (hIm n hn).1)
  refine key.trans ?_
  have hΛ := largeSieveBound_eq L q G
  have hΛn : 0 ≤ largeSieveBound L ((q : ℝ) / G ^ 2) := by rw [hΛ]; positivity
  rw [mul_assoc ((∑' k, c k) * (2 / G)), Real.mul_self_sqrt hΛn, hΛ]
  have hnum : (∑' k, c k) * (2 / G) * (L + lsLam q G * (G ^ 2 / q)) ≤ ρ * remMaj q N G := by
    unfold remMaj
    rw [← hYdef]
    have h1 : (L : ℝ) + lsLam q G * (G ^ 2 / q) ≤ 3 * N + lsLam q G * (G ^ 2 / q) := by
      linarith
    have h2 : (0 : ℝ) ≤ L + lsLam q G * (G ^ 2 / q) := by positivity
    calc (∑' k, c k) * (2 / G) * (L + lsLam q G * (G ^ 2 / q))
        ≤ ρ * (Y ^ 2 / 2) * (2 / G) * (3 * N + lsLam q G * (G ^ 2 / q)) := by
          gcongr
      _ = ρ * (Y ^ 2 / G * (3 * N + lsLam q G * (G ^ 2 / q))) := by field_simp
  calc (∑' k, c k) * (2 / G) * (L + lsLam q G * (G ^ 2 / q)) * l2I M L α * l2I M L β
      = ((∑' k, c k) * (2 / G) * (L + lsLam q G * (G ^ 2 / q))) *
          (l2I M L α * l2I M L β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnum (mul_nonneg hl0 hl0')

theorem remBlockD_proved (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N →
      ∀ ℓ : ℕ, 2 ≤ ℓ → ∀ a : ℕ → ℂ,
      ∀ F : Finset (modulusSet q σ σ), (∀ γ ∈ F, 64 * Real.pi * N < (γ : ℝ)) →
        ‖∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
            ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
              remW ℓ m n γ)‖ ≤
          (1 / 2) ^ (ℓ - 2) * (C * (1 + μ * N ^ (1 + δ)) * l2sq N a) := by
  obtain ⟨C, hC0, hC⟩ := remSum_le δ hδ hδ1
  refine ⟨C, hC0, fun q σ μ hc N hN ℓ hℓ a F hF => ?_⟩
  obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
  rw [lichtmanCusp_mu hc]
  have hpi := Real.pi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
  set g : ℝ → ℂ := fun γ => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
    ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * remW ℓ m n γ) with hg
  classical
  set F' : Finset ℝ := F.map (Function.Embedding.subtype _)
  have e1 : ∑ γ ∈ F, g γ = ∑ γ ∈ F', g γ := by rw [Finset.sum_map]; rfl
  have hF' : ∀ γ ∈ F', 64 * Real.pi * N < γ := by
    intro γ hγ
    obtain ⟨γ', hγ'F, rfl⟩ := Finset.mem_map.mp hγ
    exact hF γ' hγ'F
  set kf : ℝ → ℕ := fun γ => Nat.log 2 ⌊γ / q⌋₊
  have hmem : ∀ γ ∈ F', (q : ℝ) * 2 ^ kf γ ≤ γ ∧ γ ≤ (q : ℝ) * 2 ^ (kf γ + 1) := by
    intro γ hγ
    obtain ⟨γ', hγ'F, rfl⟩ := Finset.mem_map.mp hγ
    exact rem_modulus_dyadic hq hll γ'.2
  show ‖∑ γ ∈ F, g γ‖ ≤ _
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (t := F'.image kf)
    (fun γ hγ => Finset.mem_image_of_mem kf hγ)]
  refine (norm_sum_le _ _).trans ?_
  have hS : ∀ k ∈ F'.image kf, 64 * Real.pi * N ≤ (q : ℝ) * 2 ^ (k + 1) := by
    intro k hk
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hk
    exact ((hF' γ hγ).trans_le (hmem γ hγ).2).le
  have hblk : ∀ k ∈ F'.image kf, ‖∑ γ ∈ F' with kf γ = k, g γ‖ ≤
      (1 / 2) ^ (ℓ - 2) * remMaj q N ((q : ℝ) * 2 ^ (k + 1)) * l2sq N a := by
    intro k hk
    refine remBlock1D hq hσ hll hdi _ (by positivity) ?_ N hN ?_ ℓ hℓ a
    · intro γ hγ
      rw [Finset.mem_filter] at hγ
      obtain ⟨hγF, hk'⟩ := hγ
      obtain ⟨h1, h2⟩ := hmem γ hγF
      rw [hk'] at h1 h2
      constructor
      · rw [pow_succ]; linarith
      · exact h2
    · have := hS k hk
      nlinarith
  refine (Finset.sum_le_sum hblk).trans ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hρ : (0 : ℝ) ≤ (1 / 2) ^ (ℓ - 2) := by positivity
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC q hq N hN _ hS) hρ) hl).trans
    (le_of_eq ?_)
  ring

end Goldbach1745928.V7.Spectral
