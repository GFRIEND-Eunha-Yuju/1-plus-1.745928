import Goldbach1745928.V7.Spectral.LargeSieveHoloK1e
import Goldbach1745928.V7.Spectral.LargeSieveHoloK3b
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWeilBridge

/-!
# Holomorphic strong large sieve, K1f: summing the small moduli (owner: yuju)

`∑_{z ≤ Z} z^{η-1} ≤ Z^η/η` (Bernoulli), hence `∑_{γ = qz ≤ T} γ^{η-1} ≤ T^η/(ηq)`; with
`holo_small_modulus` and `τ(c) ≤ C c^δ` this gives `‖hBlk(holoKer)‖ ≤ C μ N^{1+δ} ‖a‖²` on
`γ ≤ N^{1-δ}`.
-/

noncomputable section

open Real Finset

namespace Goldbach1745928.V7.Spectral.HK1

lemma rpow_step {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) {z : ℝ} (hz : 1 ≤ z) :
    η * z ^ (η - 1) ≤ z ^ η - (z - 1) ^ η := by
  have hz0 : 0 < z := by linarith
  have hb := _root_.rpow_one_add_le_one_add_mul_self (s := -(1 / z))
    (by rw [neg_le_neg_iff, div_le_one hz0]; exact hz) h0 h1
  have e : z - 1 = z * (1 + -(1 / z)) := by field_simp; ring
  rw [e, Real.mul_rpow hz0.le (by
    have : 1 / z ≤ 1 := by rw [div_le_one hz0]; exact hz
    linarith)]
  have e2 : z ^ (η - 1) = z ^ η / z := by rw [Real.rpow_sub_one hz0.ne']
  rw [e2]
  have hzη : 0 ≤ z ^ η := by positivity
  calc η * (z ^ η / z) = z ^ η - z ^ η * (1 + η * -(1 / z)) := by field_simp; ring
    _ ≤ z ^ η - z ^ η * (1 + -(1 / z)) ^ η := by gcongr

lemma sum_Icc_rpow {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) (Z : ℕ) :
    ∑ z ∈ Finset.Icc 1 Z, ((z : ℕ) : ℝ) ^ (η - 1) ≤ (Z : ℝ) ^ η / η := by
  induction Z with
  | zero => simp; positivity
  | succ Z ih =>
    rw [Finset.sum_Icc_succ_top (by omega), le_div_iff₀ h0]
    rw [le_div_iff₀ h0] at ih
    have hs := rpow_step h0.le h1 (z := ((Z + 1 : ℕ) : ℝ)) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) Z])
    push_cast at hs ⊢
    simp only [add_sub_cancel_right] at hs
    nlinarith

/-- Sum of `γ^{η-1}` over distinct moduli `γ = q z ≤ T`. -/
lemma sum_moduli_rpow {η : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : 0 ≤ T)
    (F : Finset ℝ) (hF : ∀ γ ∈ F, γ ≤ T ∧ ∃ z : ℕ, 0 < z ∧ γ = q * z) :
    ∑ γ ∈ F, γ ^ (η - 1) ≤ T ^ η / (η * q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set Z := ⌊T / q⌋₊
  set f : ℝ → ℕ := fun γ => ⌊γ / q⌋₊
  have hfz : ∀ γ ∈ F, γ = q * (f γ : ℝ) := by
    intro γ hγ
    obtain ⟨-, z, -, rfl⟩ := hF γ hγ
    simp only [f]; rw [mul_div_cancel_left₀ _ hq0.ne', Nat.floor_natCast]
  have hinj : Set.InjOn f F := by
    intro x hx y hy hxy
    rw [hfz x hx, hfz y hy, hxy]
  have hsub : F.image f ⊆ Finset.Icc 1 Z := by
    intro z hz
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h1, w, hw, rfl⟩ := hF γ hγ
    simp only [f, Finset.mem_Icc]
    rw [mul_div_cancel_left₀ _ hq0.ne', Nat.floor_natCast]
    exact ⟨hw, Nat.le_floor (by rw [le_div_iff₀ hq0]; linarith)⟩
  calc ∑ γ ∈ F, γ ^ (η - 1) = ∑ z ∈ F.image f, ((q : ℝ) * z) ^ (η - 1) := by
        rw [Finset.sum_image hinj]
        exact Finset.sum_congr rfl fun γ hγ => by rw [← hfz γ hγ]
    _ ≤ ∑ z ∈ Finset.Icc 1 Z, ((q : ℝ) * z) ^ (η - 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (q : ℝ) ^ (η - 1) * ∑ z ∈ Finset.Icc 1 Z, ((z : ℕ) : ℝ) ^ (η - 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun z _ => Real.mul_rpow hq0.le (Nat.cast_nonneg _)
    _ ≤ (q : ℝ) ^ (η - 1) * ((T / q) ^ η / η) := by
        gcongr
        refine (sum_Icc_rpow h0 h1 Z).trans ?_
        gcongr
        exact Nat.floor_le (by positivity)
    _ = T ^ η / (η * q) := by
        rw [Real.div_rpow hT hq0.le, Real.rpow_sub_one hq0.ne']
        have : 0 < (q : ℝ) ^ η := by positivity
        field_simp

lemma tau_le_rpow {δ : ℝ} (hδ : 0 < δ) : ∃ Cτ : ℝ, 0 < Cτ ∧ ∀ c : ℕ, 0 < c →
    Real.sqrt (c.divisors.card) ≤ Cτ * (c : ℝ) ^ (δ / 2) := by
  obtain ⟨C, hC, h⟩ := MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.divisors_completion_loss (ε := δ) hδ
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, fun c hc => ?_⟩
  have h1 := h c hc
  have hl : 0 ≤ Real.log c := Real.log_natCast_nonneg c
  have h0 : (0 : ℝ) ≤ c.divisors.card := Nat.cast_nonneg _
  have h2 : (c.divisors.card : ℝ) ≤ C * (c : ℝ) ^ δ := by nlinarith
  calc Real.sqrt (c.divisors.card) ≤ Real.sqrt (C * (c : ℝ) ^ δ) := Real.sqrt_le_sqrt h2
    _ = Real.sqrt C * (c : ℝ) ^ (δ / 2) := by
        rw [Real.sqrt_mul hC.le, Real.sqrt_eq_rpow (_ ^ δ), ← Real.rpow_mul (Nat.cast_nonneg _)]
        ring_nf

/-- **K1**: the small moduli `γ ≤ N^{1-δ}`. -/
theorem holoKer_small {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C N0 : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, N0 ≤ N → ∀ a : ℕ → ℂ,
      ∀ F : Finset (modulusSet q σ σ), (∀ γ ∈ F, (γ : ℝ) ≤ N ^ (1 - δ)) →
      ∀ K : ℝ, 1 ≤ K → ∀ n : ℕ, (n : ℝ) * (Real.exp (-1 / K) ^ 2) ^ n ≤ 1 →
        ‖hBlk q σ N a F (holoKer (holoS n) (holoWt K))‖ ≤ C * μ * N ^ (1 + δ) * l2sq N a := by
  obtain ⟨C, N0, hC, H⟩ := holo_small_modulus hδ hδ1
  obtain ⟨Cτ, hCτ, Hτ⟩ := tau_le_rpow hδ
  refine ⟨C * Cτ * (2 / δ), max N0 1, by positivity, fun q σ μ hc N hN a F hF K hK n hn => ?_⟩
  obtain ⟨hq, hσ, hll, hdi⟩ := lichtmanCusp_props hc
  rw [lichtmanCusp_mu hc]
  have hN1 : 1 ≤ N := le_of_max_le_right hN
  have hN0 : 0 < N := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun _ _ => by positivity
  set Φ : ℝ → ℂ := fun γ => ∑ m ∈ dyadic N, ∑ n' ∈ dyadic N, (starRingEnd ℂ) (a m) * a n' *
    (kloostermanSum q σ σ m n' γ *
      holoKer (holoS n) (holoWt K) (4 * π * Real.sqrt |(m : ℝ) * n'| / γ)) with hΦ
  have hE : hBlk q σ N a F (holoKer (holoS n) (holoWt K)) =
      ∑ γ ∈ F, ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * Φ γ) := by
    unfold hBlk
    refine Finset.sum_congr rfl fun γ _ => ?_
    simp only [hΦ, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n' _ => by ring
  rw [hE]
  refine (norm_sum_le _ _).trans ?_
  set η := δ / 2 with hη
  have hb : ∀ γ ∈ F, ‖((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * Φ γ)‖ ≤
      C * Cτ * N * l2sq N a * (γ : ℝ) ^ (η - 1) := by
    intro γ hγF
    obtain ⟨z, hz, hγz⟩ := modulus_eq_mul hll γ.2
    have hc0 : 0 < q * z := Nat.mul_pos (by omega) (by omega)
    have hγc : (γ : ℝ) = ((q * z : ℕ) : ℝ) := by rw [hγz]; push_cast; ring
    have hγ0 : (0 : ℝ) < γ := by rw [hγc]; exact_mod_cast hc0
    have hcN : (((q * z : ℕ) : ℕ) : ℝ) ≤ N ^ (1 - δ) := by rw [← hγc]; exact hF γ hγF
    have h1 := H hc (le_of_max_le_left hN) hc0 hcN (dvd_mul_right q z) hK n hn a
    have hΦγ : Φ γ = ∑ m ∈ dyadic N, ∑ n' ∈ dyadic N, (starRingEnd ℂ) (a m) * a n' *
        (kloostermanSum q σ σ m n' ((q * z : ℕ) : ℝ) * holoKer (holoS n) (holoWt K)
          (4 * π * Real.sqrt |(m : ℝ) * n'| / ((q * z : ℕ) : ℝ))) := by
      simp only [hΦ]; rw [hγc]
    have ht := Hτ (q * z) hc0
    rw [← hγc] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), hΦγ]
    have hγp : (γ : ℝ) ^ (η - 1) = (γ : ℝ) ^ η / γ := Real.rpow_sub_one hγ0.ne' η
    rw [hγp]
    calc 1 / (γ : ℝ) * ‖_‖ ≤ 1 / (γ : ℝ) * (C * N * Real.sqrt ((q * z).divisors.card) * l2sq N a) := by
          gcongr
      _ ≤ 1 / (γ : ℝ) * (C * N * (Cτ * (γ : ℝ) ^ η) * l2sq N a) := by gcongr
      _ = _ := by field_simp
  refine (Finset.sum_le_sum hb).trans ?_
  rw [← Finset.mul_sum]
  classical
  set F' : Finset ℝ := F.map (Function.Embedding.subtype _)
  have e1 : ∑ γ ∈ F, (γ : ℝ) ^ (η - 1) = ∑ γ ∈ F', γ ^ (η - 1) := by rw [Finset.sum_map]; rfl
  have hT : (0 : ℝ) ≤ N ^ (1 - δ) := by positivity
  have hs := sum_moduli_rpow (η := η) (by positivity) (by linarith) hq hT F' (by
    intro γ hγ
    obtain ⟨γ', hγ'F, rfl⟩ := Finset.mem_map.mp hγ
    obtain ⟨z, hz, hγz⟩ := modulus_eq_mul hll γ'.2
    exact ⟨hF γ' hγ'F, z, by omega, hγz⟩)
  rw [e1]
  have hTη : (N ^ (1 - δ)) ^ η ≤ N ^ δ := by
    rw [← Real.rpow_mul hN0.le]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hη]; nlinarith)
  have hNd : N * N ^ δ = N ^ (1 + δ) := by rw [Real.rpow_add hN0, Real.rpow_one]
  have hX : 0 ≤ C * Cτ * N * l2sq N a := by positivity
  calc C * Cτ * N * l2sq N a * ∑ γ ∈ F', γ ^ (η - 1)
      ≤ C * Cτ * N * l2sq N a * ((N ^ (1 - δ)) ^ η / (η * q)) := by gcongr
    _ ≤ C * Cτ * N * l2sq N a * (N ^ δ / (η * q)) := by gcongr
    _ = C * Cτ * (2 / δ) * (1 / q) * (N * N ^ δ) * l2sq N a := by rw [hη]; field_simp
    _ = _ := by rw [hNd]

end Goldbach1745928.V7.Spectral.HK1
