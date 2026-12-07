import Goldbach1745928.V7.Spectral.LargeSieveHoloM2
import Goldbach1745928.V7.Spectral.LargeSieveHoloM3

/-!
# Holomorphic strong large sieve, medium moduli M4: assembly (owner: yuju2)

`holoKer_medium_proved`: `hB_holoKer_le` with `L = ∑_G expMaj·‖a‖²`, `D = ∑_G (16πN/G) expMaj·‖a‖²`
(`fiber_bound`, `block_sin`, `block_xcos`), then `expMaj_med` and `card_blocks` with `η = ε/4`.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

namespace HM

lemma div_le_rpow' {N G η : ℝ} (hN : 0 < N) (hG : N ^ (1 - η) < G) : N / G ≤ N ^ η := by
  have hG0 : 0 < G := lt_of_le_of_lt (by positivity) hG
  rw [div_le_iff₀ hG0]
  have e : N = N ^ (1 - η) * N ^ η := by rw [← Real.rpow_add hN]; simp
  calc N = N ^ (1 - η) * N ^ η := e
    _ ≤ G * N ^ η := by gcongr
    _ = N ^ η * G := by ring

lemma hBlk_eq_hB {q : ℕ} {σ : SL2R} {N : ℝ} {a : ℕ → ℂ} (F : Finset (modulusSet q σ σ))
    (f : ℝ → ℂ) : hBlk q σ N a F f = hB q σ N a (F.map (Function.Embedding.subtype _)) f := by
  unfold hBlk hB; rw [Finset.sum_map]; rfl

end HM

open HM

set_option maxHeartbeats 1000000 in
theorem holoKer_medium_proved (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∀ F : Finset (modulusSet q σ σ),
        (∀ γ ∈ F, N ^ (1 - ε / 4) < (γ : ℝ) ∧ (γ : ℝ) ≤ 64 * Real.pi * N) →
      ∀ K : ℝ, 1 ≤ K → ∀ n : ℕ, (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1 →
        ‖hBlk q σ N a F (holoKer (holoS n) (holoWt K))‖ ≤
          C * (1 + μ * N ^ (1 + ε)) * l2sq N a := by
  set η : ℝ := ε / 4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η ≤ 1 := by rw [hη]; linarith
  have hpi := Real.pi_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨A, hA0, hA⟩ := expMaj_med η hη0 hη1
  set cc : ℝ := 128 * Real.pi / (η * Real.log 2) + 2 with hcc
  have hcc0 : 0 ≤ cc := by rw [hcc]; positivity
  refine ⟨CM * (cc * ((2 + 16 * Real.pi) * A) * (64 * Real.pi + 1)), by
    have := CM_nonneg; positivity, fun q σ μ hc N hN a F hF K hK n hn => ?_⟩
  obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
  rw [lichtmanCusp_mu hc]
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hN0 : 0 < N := by linarith
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  have hRHS : 0 ≤ CM * (cc * ((2 + 16 * Real.pi) * A) * (64 * Real.pi + 1)) *
      (1 + 1 / (q : ℝ) * N ^ (1 + ε)) * l2sq N a := by
    have := CM_nonneg; positivity
  rcases F.eq_empty_or_nonempty with hFe | ⟨γ0, hγ0⟩
  · subst hFe
    rw [show hBlk q σ N a ∅ (holoKer (holoS n) (holoWt K)) = 0 by simp [hBlk], norm_zero]
    exact hRHS
  -- q ≤ 64πN
  have hqN : (q : ℝ) ≤ 64 * Real.pi * N := by
    obtain ⟨z, hz1, hz⟩ := modulus_eq_mul hll γ0.2
    have hzr : (1 : ℝ) ≤ z := by exact_mod_cast hz1
    have : (q : ℝ) ≤ (γ0 : ℝ) := by rw [hz]; nlinarith
    linarith [(hF γ0 hγ0).2]
  rw [hBlk_eq_hB]
  set F' : Finset ℝ := F.map (Function.Embedding.subtype _) with hF'd
  have hF'm : ∀ γ ∈ F', γ ∈ modulusSet q σ σ ∧ N ^ (1 - η) < γ ∧ γ ≤ 64 * Real.pi * N := by
    intro γ hγ
    obtain ⟨γ', hγ'F, rfl⟩ := Finset.mem_map.mp hγ
    exact ⟨γ'.2, hF γ' hγ'F⟩
  set S := F'.image (kf q) with hS
  have hSk : ∀ k ∈ S, 2 * (q : ℝ) ≤ (q : ℝ) * 2 ^ (k + 1) ∧
      N ^ (1 - η) < (q : ℝ) * 2 ^ (k + 1) ∧ (q : ℝ) * 2 ^ (k + 1) ≤ 128 * Real.pi * N := by
    intro k hk
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨hm, h1, h2⟩ := hF'm γ hγ
    obtain ⟨b1, b2, b3⟩ := block_index hq hll hm
    exact ⟨b3, h1.trans_le b1, by linarith⟩
  set M : ℝ → ℝ := fun G => expMaj q N 1 G * l2sq N a
  set M' : ℝ → ℝ := fun G => 16 * Real.pi * N / G * expMaj q N 1 G * l2sq N a
  have hM0 : ∀ G, 0 < G → 0 ≤ expMaj q N 1 G := fun G hG => by
    have : 0 ≤ lsLam q G := by unfold lsLam; positivity
    unfold expMaj; positivity
  have hT : ∀ θ, 0 ≤ θ → θ ≤ 1 → ‖hB q σ N a F' (fun x => ((Real.sin (x * θ) : ℝ) : ℂ))‖ ≤
      ∑ k ∈ S, M ((q : ℝ) * 2 ^ (k + 1)) := fun θ h0 h1 =>
    fiber_bound hq hll F' (fun γ hγ => (hF'm γ hγ).1) _ M fun G hG C _ hC =>
      block_sin hq hσ hll hdi hG hC hN h0 h1
  have hT' : ∀ θ, 0 ≤ θ → θ ≤ 1 →
      ‖hB q σ N a F' (fun x => ((x * Real.cos (x * θ) : ℝ) : ℂ))‖ ≤
      ∑ k ∈ S, M' ((q : ℝ) * 2 ^ (k + 1)) := fun θ h0 h1 =>
    fiber_bound hq hll F' (fun γ hγ => (hF'm γ hγ).1) _ M' fun G hG C _ hC =>
      block_xcos hq hσ hll hdi hG hC hN h0 h1
  have hL0 : 0 ≤ ∑ k ∈ S, M ((q : ℝ) * 2 ^ (k + 1)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hM0 _ (by positivity)) hl
  have hD0 : 0 ≤ ∑ k ∈ S, M' ((q : ℝ) * 2 ^ (k + 1)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (by positivity) (hM0 _ (by positivity))) hl
  have hmain := hB_holoKer_le hK n hn hL0 hD0 hT hT'
  set X : ℝ := N ^ η with hXd
  have hX2 : (1 / 2 : ℝ) ≤ X := half_le_rpow η hη0 hη1 N hN
  set B : ℝ := (2 + 16 * Real.pi) * X * (A * N ^ (2 * η) * (1 + N / q)) * l2sq N a with hBd
  have hk : ∀ k ∈ S, M ((q : ℝ) * 2 ^ (k + 1)) + M' ((q : ℝ) * 2 ^ (k + 1)) ≤ B := by
    intro k hk
    obtain ⟨h1, h2, h3⟩ := hSk k hk
    set G : ℝ := (q : ℝ) * 2 ^ (k + 1)
    have hG0 : 0 < G := by positivity
    have hu := div_le_rpow' hN0 h2
    have hE := hA q hq N hN G h1 h2 h3
    have hE0 := hM0 G hG0
    have hf : 1 + 16 * Real.pi * N / G ≤ (2 + 16 * Real.pi) * X := by
      have : 16 * Real.pi * N / G = 16 * Real.pi * (N / G) := by ring
      rw [this]; nlinarith
    have e : M G + M' G = (1 + 16 * Real.pi * N / G) * expMaj q N 1 G * l2sq N a := by
      simp only [M, M']; ring
    rw [e, hBd]
    have : 0 ≤ 1 + 16 * Real.pi * N / G := by positivity
    gcongr
  have hsum : ∑ k ∈ S, M ((q : ℝ) * 2 ^ (k + 1)) + ∑ k ∈ S, M' ((q : ℝ) * 2 ^ (k + 1)) ≤
      S.card * B := by
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ k ∈ S, B := Finset.sum_le_sum hk
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcard := card_blocks η hη0 hη1 q hq N hN S fun k hk => (hSk k hk).2.2
  rw [← hcc] at hcard
  have hB0 : 0 ≤ B := by rw [hBd]; positivity
  have hXX : X * X * N ^ (2 * η) = N ^ ε := by
    rw [hXd, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; rw [hη]; ring
  have hNq : 1 + N / q ≤ (64 * Real.pi + 1) * (N / q) := by
    have : 1 ≤ 64 * Real.pi * (N / q) := by
      rw [mul_div_assoc', le_div_iff₀ hq0]; linarith
    nlinarith
  have hfin : (S.card : ℝ) * B ≤ cc * ((2 + 16 * Real.pi) * A) * (64 * Real.pi + 1) *
      (1 / (q : ℝ) * N ^ (1 + ε)) * l2sq N a := by
    calc (S.card : ℝ) * B ≤ (cc * X) * B := by gcongr
      _ = cc * ((2 + 16 * Real.pi) * A) * (X * X * N ^ (2 * η)) * (1 + N / q) * l2sq N a := by
          rw [hBd]; ring
      _ ≤ cc * ((2 + 16 * Real.pi) * A) * N ^ ε * ((64 * Real.pi + 1) * (N / q)) * l2sq N a := by
          rw [hXX]; gcongr
      _ = _ := by
          rw [Real.rpow_add hN0, Real.rpow_one]; ring
  have hC0 : 0 ≤ cc * ((2 + 16 * Real.pi) * A) * (64 * Real.pi + 1) := by positivity
  have hCM := CM_nonneg
  calc _ ≤ CM * (∑ k ∈ S, M ((q : ℝ) * 2 ^ (k + 1)) + ∑ k ∈ S, M' ((q : ℝ) * 2 ^ (k + 1))) :=
        hmain
    _ ≤ CM * (cc * ((2 + 16 * Real.pi) * A) * (64 * Real.pi + 1) *
          (1 / (q : ℝ) * N ^ (1 + ε)) * l2sq N a) := by gcongr; exact hsum.trans hfin
    _ ≤ _ := by
        have : 0 ≤ CM * (cc * ((2 + 16 * Real.pi) * A) * (64 * Real.pi + 1)) * l2sq N a := by
          positivity
        nlinarith

end Goldbach1745928.V7.Spectral
