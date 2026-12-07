import Goldbach1745928.V7.Spectral.LargeSieveHoloM1
import Goldbach1745928.V7.Spectral.LargeSieveHoloRemSum

/-!
# Holomorphic strong large sieve, medium moduli M2: fibres and numerics (owner: yuju2)

`fiber_bound`: fibre a finite set of moduli into dyadic blocks `G = q2^{k+1}` and sum a block
majorant. `card_blocks`: the number of blocks with `G ≤ 128πN` is `≪_η N^η`.
`expMaj_med`: for `2q ≤ G`, `N^{1-η} < G ≤ 128πN`: `expMaj q N 1 G ≪_η N^{2η}(1 + N/q)`.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

namespace HM

/-- The dyadic index of a modulus. -/
def kf (q : ℕ) (γ : ℝ) : ℕ := Nat.log 2 ⌊γ / q⌋₊

lemma fiber_bound {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hll : LowerLeftDvd q σ) {N : ℝ} {a : ℕ → ℂ}
    (F : Finset ℝ) (hF : ∀ γ ∈ F, γ ∈ modulusSet q σ σ) (f : ℝ → ℂ) (M : ℝ → ℝ)
    (hblk : ∀ G : ℝ, 0 < G → ∀ C ⊆ F, (∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) → ‖hB q σ N a C f‖ ≤ M G) :
    ‖hB q σ N a F f‖ ≤ ∑ k ∈ F.image (kf q), M ((q : ℝ) * 2 ^ (k + 1)) := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set g : ℝ → ℂ := fun γ => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
    ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
      f (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ)) with hg
  have hsub : ∀ C, hB q σ N a C f = ∑ γ ∈ C, g γ := fun C => rfl
  rw [hsub, ← Finset.sum_fiberwise_of_maps_to (t := F.image (kf q))
    (fun γ hγ => Finset.mem_image_of_mem (kf q) hγ)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [← hsub]
  refine hblk _ (by positivity) _ (Finset.filter_subset _ _) fun γ hγ => ?_
  rw [Finset.mem_filter] at hγ
  obtain ⟨hγF, hk'⟩ := hγ
  obtain ⟨h1, h2⟩ := HoloRem.rem_modulus_dyadic hq hll (hF γ hγF)
  simp only [kf] at hk'
  rw [hk'] at h1 h2
  constructor
  · rw [pow_succ]; linarith
  · exact h2

lemma block_index {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hll : LowerLeftDvd q σ) {γ : ℝ}
    (hγ : γ ∈ modulusSet q σ σ) :
    γ ≤ (q : ℝ) * 2 ^ (kf q γ + 1) ∧ (q : ℝ) * 2 ^ (kf q γ + 1) ≤ 2 * γ ∧
      2 * (q : ℝ) ≤ (q : ℝ) * 2 ^ (kf q γ + 1) := by
  obtain ⟨h1, h2⟩ := HoloRem.rem_modulus_dyadic hq hll hγ
  have hq0 : (0 : ℝ) ≤ q := by positivity
  refine ⟨h2, by rw [pow_succ]; simp only [kf] at *; linarith, ?_⟩
  have : (2 : ℝ) ≤ 2 ^ (kf q γ + 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  nlinarith

lemma card_blocks (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (q : ℕ) (hq : 1 ≤ q) (N : ℝ)
    (hN : 1 / 2 ≤ N) (S : Finset ℕ) (hS : ∀ k ∈ S, (q : ℝ) * 2 ^ (k + 1) ≤ 128 * Real.pi * N) :
    (S.card : ℝ) ≤ (128 * Real.pi / (η * Real.log 2) + 2) * N ^ η := by
  have hpi := Real.pi_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set Z : ℝ := 128 * Real.pi * N with hZ
  have hZ1 : 1 ≤ Z := by rw [hZ]; nlinarith [Real.pi_gt_three]
  set t : ℝ := Real.log Z / Real.log 2 with ht
  have ht0 : 0 ≤ t := div_nonneg (Real.log_nonneg hZ1) hl2.le
  have hsub : S ⊆ Finset.range (⌊t⌋₊ + 1) := by
    intro k hk
    rw [Finset.mem_range, Nat.lt_succ_iff]
    apply Nat.le_floor
    rw [ht, le_div_iff₀ hl2]
    have h2 : (2 : ℝ) ^ k ≤ Z := by
      have := hS k hk
      have h3 : (2 : ℝ) ^ k ≤ (q : ℝ) * 2 ^ (k + 1) := by
        rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
      linarith
    have := Real.log_le_log (by positivity) h2
    rwa [Real.log_pow] at this
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  have hc' : (S.card : ℝ) ≤ t + 1 := by
    have : (S.card : ℝ) ≤ (⌊t⌋₊ : ℝ) + 1 := by exact_mod_cast hc
    linarith [Nat.floor_le ht0]
  have hlog : Real.log Z ≤ Z ^ η / η := Real.log_le_rpow_div (by linarith) hη
  have hZη : Z ^ η ≤ 128 * Real.pi * N ^ η := by
    rw [hZ, Real.mul_rpow (by positivity) (by linarith)]
    gcongr
    calc (128 * Real.pi) ^ η ≤ (128 * Real.pi) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [Real.pi_gt_three]) hη1
      _ = _ := Real.rpow_one _
  have hNη : (1 / 2 : ℝ) ≤ N ^ η := by
    have h1 : ((1 : ℝ) / 2) ^ (1 : ℝ) ≤ (1 / 2) ^ η :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hη1
    have h2 : ((1 : ℝ) / 2) ^ η ≤ N ^ η := Real.rpow_le_rpow (by norm_num) hN hη.le
    rw [Real.rpow_one] at h1; linarith
  have ht1 : t ≤ 128 * Real.pi / (η * Real.log 2) * N ^ η := by
    rw [ht, div_le_iff₀ hl2]
    calc Real.log Z ≤ Z ^ η / η := hlog
      _ ≤ 128 * Real.pi * N ^ η / η := by gcongr
      _ = _ := by field_simp
  nlinarith

lemma half_le_rpow (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (N : ℝ) (hN : 1 / 2 ≤ N) :
    (1 / 2 : ℝ) ≤ N ^ η := by
  have h1 : ((1 : ℝ) / 2) ^ (1 : ℝ) ≤ (1 / 2) ^ η :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hη1
  have h2 : ((1 : ℝ) / 2) ^ η ≤ N ^ η := Real.rpow_le_rpow (by norm_num) hN hη.le
  rw [Real.rpow_one] at h1; linarith

set_option maxHeartbeats 1000000 in
lemma expMaj_med (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1 / 2 ≤ N → ∀ G : ℝ, 2 * (q : ℝ) ≤ G →
      N ^ (1 - η) < G → G ≤ 128 * Real.pi * N →
      expMaj q N 1 G ≤ A * N ^ (2 * η) * (1 + N / q) := by
  have hpi := Real.pi_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := (4 / ((2 * η / 2) * Real.log 2) + 14) * (128 * Real.pi) with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  refine ⟨Real.exp 6 * (12 + 4 + 64 * Real.pi + 2 * (2 + 32 * Real.pi) * c * (128 * Real.pi)),
    by positivity, fun q hq N hN G hqG hNG hGN => ?_⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hN0 : 0 < N := by linarith
  have hG2 : 2 ≤ G := by linarith
  have hG0 : 0 < G := by linarith
  set X : ℝ := N ^ η with hX
  have hX2 : (1 / 2 : ℝ) ≤ X := half_le_rpow η hη hη1 N hN
  have hXX : N ^ (2 * η) = X * X := by
    rw [hX, ← Real.rpow_add hN0]; ring_nf
  -- u = N/G ≤ X
  have hu : N / G ≤ X := by
    rw [div_le_iff₀ hG0]
    have e : N = N ^ (1 - η) * X := by
      rw [hX, ← Real.rpow_add hN0]; simp
    calc N = N ^ (1 - η) * X := e
      _ ≤ G * X := by gcongr
      _ = X * G := by ring
  have hu0 : 0 ≤ N / G := by positivity
  -- λ ≤ c X
  have hlam : lsLam q G ≤ c * X := by
    have h := lsLam_le_rpow (2 * η) (by linarith) q hq G (by linarith)
    rw [show 2 * η / 2 = η by ring] at h
    have hGη : G ^ η ≤ 128 * Real.pi * X := by
      calc G ^ η ≤ (128 * Real.pi * N) ^ η := Real.rpow_le_rpow hG0.le hGN hη.le
        _ = (128 * Real.pi) ^ η * X := by rw [Real.mul_rpow (by positivity) hN0.le]
        _ ≤ (128 * Real.pi) * X := by
            gcongr
            calc (128 * Real.pi) ^ η ≤ (128 * Real.pi) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by nlinarith [Real.pi_gt_three]) hη1
              _ = _ := Real.rpow_one _
    rw [show 2 * η / 2 = η by ring] at hc
    rw [hc]
    calc lsLam q G ≤ (4 / (η * Real.log 2) + 14) * G ^ η := h
      _ ≤ (4 / (η * Real.log 2) + 14) * (128 * Real.pi * X) := by gcongr
      _ = _ := by ring
  have hlam0 : 0 ≤ lsLam q G := by unfold lsLam; positivity
  have hGq : G / q ≤ 128 * Real.pi * (N / q) := by
    rw [div_le_iff₀ hq0]; field_simp; linarith
  have hY : 16 * Real.pi * 1 * N / G = 16 * Real.pi * (N / G) := by ring
  have e : expMaj q N 1 G = Real.exp 6 * (6 * (N / G) + 2 / G + 4 * (16 * Real.pi * (N / G)) / G +
      2 * (1 + 2 * (16 * Real.pi * (N / G))) * lsLam q G * (G / q)) := by
    unfold expMaj; rw [hY]; field_simp; ring
  rw [e]
  have h2G : 2 / G ≤ 1 := by rw [div_le_iff₀ hG0]; linarith
  have h3 : 4 * (16 * Real.pi * (N / G)) / G ≤ 32 * Real.pi * X := by
    rw [div_le_iff₀ hG0]
    have : 64 * Real.pi * (N / G) ≤ 64 * Real.pi * X := by gcongr
    have : 0 ≤ X * (G - 2) := mul_nonneg (by linarith) (by linarith)
    nlinarith
  have h4 : 2 * (1 + 2 * (16 * Real.pi * (N / G))) * lsLam q G * (G / q) ≤
      2 * (1 + 32 * Real.pi * X) * (c * X) * (128 * Real.pi * (N / q)) := by
    have : 1 + 2 * (16 * Real.pi * (N / G)) ≤ 1 + 32 * Real.pi * X := by nlinarith
    gcongr
  have hNq : 0 ≤ N / q := by positivity
  set w := N / q
  have he := Real.exp_pos 6
  rw [hXX]
  have k1 : 6 * (N / G) + 2 / G + 4 * (16 * Real.pi * (N / G)) / G ≤
      (12 + 4 + 64 * Real.pi) * (X * X) := by
    have hx1 : X ≤ 2 * (X * X) := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ X) (by linarith : (0 : ℝ) ≤ 2 * X - 1)
      linarith [show X * (2 * X - 1) = 2 * (X * X) - X by ring]
    have hx2 : 1 ≤ 4 * (X * X) := by
      have := mul_le_mul hX2 hX2 (by norm_num) (by linarith)
      linarith
    have : 32 * Real.pi * X ≤ 64 * Real.pi * (X * X) := by
      have := mul_le_mul_of_nonneg_left hx1 (by positivity : (0 : ℝ) ≤ 32 * Real.pi)
      linarith
    linarith
  have hx1' : X ≤ 2 * (X * X) := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ X) (by linarith : (0 : ℝ) ≤ 2 * X - 1)
    linarith [show X * (2 * X - 1) = 2 * (X * X) - X by ring]
  have k2 : 2 * (1 + 32 * Real.pi * X) * (c * X) * (128 * Real.pi * w) ≤
      2 * (2 + 32 * Real.pi) * c * (128 * Real.pi) * (X * X) * w := by
    have h5 : (1 + 32 * Real.pi * X) * X ≤ (2 + 32 * Real.pi) * (X * X) := by
      calc (1 + 32 * Real.pi * X) * X = X + 32 * Real.pi * (X * X) := by ring
        _ ≤ 2 * (X * X) + 32 * Real.pi * (X * X) := by linarith
        _ = _ := by ring
    have hh : 0 ≤ 2 * c * (128 * Real.pi * w) := by positivity
    have h6 := mul_le_mul_of_nonneg_left h5 hh
    calc 2 * (1 + 32 * Real.pi * X) * (c * X) * (128 * Real.pi * w)
        = 2 * c * (128 * Real.pi * w) * ((1 + 32 * Real.pi * X) * X) := by ring
      _ ≤ 2 * c * (128 * Real.pi * w) * ((2 + 32 * Real.pi) * (X * X)) := h6
      _ = _ := by ring
  have hXX0 : 0 ≤ X * X := by positivity
  have k3 : (12 + 4 + 64 * Real.pi) * (X * X) + 2 * (2 + 32 * Real.pi) * c * (128 * Real.pi) *
      (X * X) * w ≤ (12 + 4 + 64 * Real.pi + 2 * (2 + 32 * Real.pi) * c * (128 * Real.pi)) *
        (X * X) * (1 + w) := by
    have : 0 ≤ (12 + 4 + 64 * Real.pi) * (X * X) * w := by positivity
    have : 0 ≤ 2 * (2 + 32 * Real.pi) * c * (128 * Real.pi) * (X * X) := by positivity
    nlinarith
  calc Real.exp 6 * (6 * (N / G) + 2 / G + 4 * (16 * Real.pi * (N / G)) / G +
        2 * (1 + 2 * (16 * Real.pi * (N / G))) * lsLam q G * (G / q))
      ≤ Real.exp 6 * ((12 + 4 + 64 * Real.pi + 2 * (2 + 32 * Real.pi) * c * (128 * Real.pi)) *
        (X * X) * (1 + w)) := by gcongr; linarith
    _ = _ := by ring

end HM

end Goldbach1745928.V7.Spectral
