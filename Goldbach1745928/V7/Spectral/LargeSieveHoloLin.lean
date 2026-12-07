import Goldbach1745928.V7.Spectral.LargeSieveHoloLinSum
import Goldbach1745928.V7.Spectral.LargeSieveHoloAL

/-!
# Holomorphic part, `k = 2` linear term: `linBlock_proved` (owner: spec1)

Fibre `F` into dyadic blocks `G = q2^{k+1}`; blocks `G ≤ G₀` by `linBlock1` (large sieve),
blocks `G > G₀` by `weilBlock` (Weil at `∞`; at `1/s` via Atkin–Lehner,
`norm_kloostermanSum_sigmaCusp`).
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

namespace HoloLin

open HoloRem

/-- Large blocks. -/
lemma linLarge_le (Cτ : ℝ) (hCτ : 0 < Cτ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1 / 2 ≤ N → ∀ S : Finset ℕ,
      (∀ k ∈ S, linG0 N ≤ (q : ℝ) * 2 ^ (k + 1)) →
      ∑ k ∈ S, 16 * Real.pi * N * (N + 1) * Cτ * Real.sqrt (2 * N) *
        ((q : ℝ) * 2 ^ (k + 1)) ^ (-(5 : ℝ) / 12) ≤ C := by
  have hpi := Real.pi_pos
  set η : ℝ := 5 / 12
  set K : ℝ := (1 - 1 / (2 : ℝ) ^ η)⁻¹ with hK
  have hK0 : 0 ≤ K := by
    have : 1 < (2 : ℝ) ^ η := Real.one_lt_rpow (by norm_num) (by norm_num)
    have : 1 / (2 : ℝ) ^ η < 1 := by rw [div_lt_one (by linarith)]; exact this
    rw [hK]; exact inv_nonneg.mpr (by linarith)
  refine ⟨16 * Real.pi * Cτ * 3 / 4 * K / (64 * Real.pi) ^ η, by positivity,
    fun q hq N hN S hS => ?_⟩
  have hN0 : 0 < N := by linarith
  have hG0 : 0 < linG0 N := by unfold linG0; positivity
  have e : ∀ k ∈ S, ((q : ℝ) * 2 ^ (k + 1)) ^ (-(5 : ℝ) / 12) =
      1 / ((q : ℝ) * 2 ^ (k + 1)) ^ η := by
    intro k _
    rw [show -(5 : ℝ) / 12 = -η by norm_num, Real.rpow_neg (by positivity), one_div]
  rw [Finset.sum_congr rfl fun k hk => by rw [e k hk], ← Finset.mul_sum]
  have s := inv_dyadic_sum η (by norm_num) q (linG0 N) hG0 S hS
  rw [← hK] at s
  have hP : 0 ≤ 16 * Real.pi * N * (N + 1) * Cτ * Real.sqrt (2 * N) := by positivity
  refine (mul_le_mul_of_nonneg_left s hP).trans (le_of_eq_of_le rfl ?_)
  have hG0e : linG0 N ^ η = (64 * Real.pi) ^ η * ((2 * N) ^ 2 * Real.sqrt (2 * N)) := by
    unfold linG0
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_add (by positivity)]
    norm_num
  rw [hG0e]
  have hs : 0 < Real.sqrt (2 * N) := Real.sqrt_pos.mpr (by positivity)
  have h64 : 0 < (64 * Real.pi) ^ η := by positivity
  rw [mul_one_div, mul_div_assoc', div_le_div_iff₀ (by positivity) h64]
  have hNN : N * (N + 1) ≤ 3 / 4 * (2 * N) ^ 2 := by nlinarith
  have : 16 * Real.pi * N * (N + 1) * Cτ * Real.sqrt (2 * N) * K * (64 * Real.pi) ^ η =
      (16 * Real.pi * Cτ * K * Real.sqrt (2 * N) * (64 * Real.pi) ^ η) * (N * (N + 1)) := by
    ring
  rw [this]
  have h0 : 0 ≤ 16 * Real.pi * Cτ * K * Real.sqrt (2 * N) * (64 * Real.pi) ^ η := by positivity
  calc (16 * Real.pi * Cτ * K * Real.sqrt (2 * N) * (64 * Real.pi) ^ η) * (N * (N + 1))
      ≤ (16 * Real.pi * Cτ * K * Real.sqrt (2 * N) * (64 * Real.pi) ^ η) *
          (3 / 4 * (2 * N) ^ 2) := by gcongr
    _ = _ := by ring

/-- Weil bound at Lichtman's cusps. -/
lemma cusp_weil {q : ℕ} {σ : SL2R} {μ : ℝ} (hc : LichtmanCusp q σ μ) {γ : ℝ}
    (hγ : γ ∈ modulusSet q σ σ) :
    ∃ c : ℕ, 0 < c ∧ γ = c ∧ ∀ m n : ℤ, ‖kloostermanSum q σ σ m n γ‖ ≤
      (c.divisors.card : ℝ) * Real.sqrt (c.gcd ((m : ZMod c).val.gcd n.natAbs)) *
        Real.sqrt c := by
  obtain ⟨hq, -, hll, -⟩ := lichtmanCusp_props hc
  obtain ⟨z, hz1, hz⟩ := modulus_eq_mul hll hγ
  have hc0 : 0 < q * z := Nat.mul_pos (by omega) (by omega)
  refine ⟨q * z, hc0, by rw [hz]; push_cast; ring, fun m n => ?_⟩
  have hγc : γ = ((q * z : ℕ) : ℝ) := by rw [hz]; push_cast; ring
  rw [hγc]
  cases hc with
  | infty q hq => exact norm_kloostermanSum_one_le hc0 (dvd_mul_right q z) m n
  | invS r s hr hs hrs =>
    rw [norm_kloostermanSum_sigmaCusp (by omega) (by omega) hrs hc0 (dvd_mul_right _ z)]
    exact norm_kloostermanSum_one_le hc0 (dvd_mul_right _ z) m n

end HoloLin

open HoloLin HoloRem

theorem linBlock_proved (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∀ F : Finset (modulusSet q σ σ), (∀ γ ∈ F, 64 * Real.pi * N < (γ : ℝ)) →
        ‖∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
            ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
              linW m n γ)‖ ≤
          C * (1 + μ * N ^ (1 + δ)) * l2sq N a := by
  obtain ⟨Cτ, hCτ, hτ⟩ := tau_le
  obtain ⟨C1, hC10, hC1⟩ := linSmall_le δ hδ hδ1
  obtain ⟨C2, hC20, hC2⟩ := linLarge_le Cτ hCτ
  refine ⟨C1 + C2, by positivity, fun q σ μ hc N hN a F hF => ?_⟩
  obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
  rw [lichtmanCusp_mu hc]
  have hpi := Real.pi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
  set g : ℝ → ℂ := fun γ => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
    ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * linW m n γ) with hg
  classical
  set F' : Finset ℝ := F.map (Function.Embedding.subtype _)
  have e1 : ∑ γ ∈ F, g γ = ∑ γ ∈ F', g γ := by rw [Finset.sum_map]; rfl
  have hF'm : ∀ γ ∈ F', γ ∈ modulusSet q σ σ := by
    intro γ hγ
    obtain ⟨γ', -, rfl⟩ := Finset.mem_map.mp hγ
    exact γ'.2
  have hF' : ∀ γ ∈ F', 64 * Real.pi * N < γ := by
    intro γ hγ
    obtain ⟨γ', hγ'F, rfl⟩ := Finset.mem_map.mp hγ
    exact hF γ' hγ'F
  set kf : ℝ → ℕ := fun γ => Nat.log 2 ⌊γ / q⌋₊
  have hmem : ∀ γ ∈ F', (q : ℝ) * 2 ^ kf γ ≤ γ ∧ γ ≤ (q : ℝ) * 2 ^ (kf γ + 1) :=
    fun γ hγ => rem_modulus_dyadic hq hll (hF'm γ hγ)
  show ‖∑ γ ∈ F, g γ‖ ≤ _
  rw [e1, ← Finset.sum_fiberwise_of_maps_to (t := F'.image kf)
    (fun γ hγ => Finset.mem_image_of_mem kf hγ)]
  refine (norm_sum_le _ _).trans ?_
  set S := F'.image kf
  have hS : ∀ k ∈ S, 64 * Real.pi * N ≤ (q : ℝ) * 2 ^ (k + 1) := by
    intro k hk
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hk
    exact ((hF' γ hγ).trans_le (hmem γ hγ).2).le
  set Gk : ℕ → ℝ := fun k => (q : ℝ) * 2 ^ (k + 1)
  set b : ℕ → ℝ := fun k => if Gk k ≤ linG0 N then linMaj q N (Gk k) else
    16 * Real.pi * N * (N + 1) * Cτ * Real.sqrt (2 * N) * Gk k ^ (-(5 : ℝ) / 12)
  have hblk : ∀ k ∈ S, ‖∑ γ ∈ F' with kf γ = k, g γ‖ ≤ b k * l2sq N a := by
    intro k hk
    have hGk : 0 < Gk k := by positivity
    have hCk : ∀ γ ∈ F'.filter (fun γ => kf γ = k), Gk k / 2 ≤ γ ∧ γ ≤ Gk k := by
      intro γ hγ
      rw [Finset.mem_filter] at hγ
      obtain ⟨hγF, hk'⟩ := hγ
      obtain ⟨h1, h2⟩ := hmem γ hγF
      rw [hk'] at h1 h2
      constructor
      · simp only [Gk]; rw [pow_succ]; linarith
      · exact h2
    simp only [b]
    split_ifs with hsmall
    · refine linBlock1 hq hσ hll hdi _ hGk hCk N hN ?_ a
      have := hS k hk
      simp only [Gk]; nlinarith
    · refine weilBlock N hN a Cτ hCτ _ hGk ?_ ?_
      · intro γ hγ
        obtain ⟨h1, h2⟩ := hCk γ hγ
        obtain ⟨c, hc0, hγc, -⟩ := cusp_weil hc (hF'm γ (Finset.mem_filter.mp hγ).1)
        exact ⟨h1, h2, c, hc0, hγc⟩
      · intro γ hγ m hm n hn
        obtain ⟨c, hc0, hγc, hW⟩ := cusp_weil hc (hF'm γ (Finset.mem_filter.mp hγ).1)
        rw [hγc]
        rw [hγc] at hW
        exact weil_form Cτ hCτ hτ hc0 N (m : ℤ) n hn _ (hW m n)
  refine (Finset.sum_le_sum hblk).trans ?_
  rw [← Finset.sum_mul]
  have hsplit : ∑ k ∈ S, b k = ∑ k ∈ S with Gk k ≤ linG0 N, linMaj q N (Gk k) +
      ∑ k ∈ S with ¬ Gk k ≤ linG0 N,
        16 * Real.pi * N * (N + 1) * Cτ * Real.sqrt (2 * N) * Gk k ^ (-(5 : ℝ) / 12) := by
    simp only [b]; rw [Finset.sum_ite]
  have h1 := hC1 q hq N hN (S.filter fun k => Gk k ≤ linG0 N) (by
    intro k hk
    rw [Finset.mem_filter] at hk
    exact ⟨hS k hk.1, hk.2⟩)
  have h2 := hC2 q hq N hN (S.filter fun k => ¬ Gk k ≤ linG0 N) (by
    intro k hk
    rw [Finset.mem_filter] at hk
    exact (not_le.mp hk.2).le)
  have hNq : 0 ≤ N ^ (1 + δ) / q := by positivity
  have hb : ∑ k ∈ S, b k ≤ (C1 + C2) * (1 + 1 / q * N ^ (1 + δ)) := by
    rw [hsplit, one_div_mul_eq_div]
    have := h1.trans_eq rfl
    nlinarith
  exact (mul_le_mul_of_nonneg_right hb hl)

end Goldbach1745928.V7.Spectral
