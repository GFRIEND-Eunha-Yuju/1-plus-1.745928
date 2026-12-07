import Goldbach1745928.V7.Spectral.LargeSieveHoloRemBlock

/-!
# Holomorphic part, large moduli `γ > 64πN`: summing the remainder blocks (owner: spec1)

Fibre `F` by `k = log₂⌊γ/q⌋` into blocks `γ ∈ [G/2, G]`, `G = q2^{k+1} > 64πN`, apply
`remBlock1`, and sum `remMaj q N G ≤ A N³/(T² G) + B N² G^{δ/2-1}/q` (`T = 64πN`) over the
dyadic `G ≥ T`: `≪ 1 + N^{1+δ/2}/q`.
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

namespace HoloRem

/-- Sum of `G^{-η}` over dyadic `G = q2^{k+1} ≥ T` (distinct `k`). -/
lemma inv_dyadic_sum (η : ℝ) (hη : 0 < η) (q : ℕ) (T : ℝ) (hT : 0 < T) (S : Finset ℕ)
    (hS : ∀ k ∈ S, T ≤ (q : ℝ) * 2 ^ (k + 1)) :
    ∑ k ∈ S, 1 / ((q : ℝ) * 2 ^ (k + 1)) ^ η ≤ (1 - 1 / (2 : ℝ) ^ η)⁻¹ * (1 / T ^ η) := by
  have h2η : 1 < (2 : ℝ) ^ η := Real.one_lt_rpow (by norm_num) hη
  set r : ℝ := 1 / (2 : ℝ) ^ η with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by linarith)]; exact h2η
  have hs0 : 0 ≤ (1 - r)⁻¹ := inv_nonneg.mpr (by linarith)
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp only [Finset.sum_empty]; positivity
  set k0 := S.min' hne
  have hk0 := hS k0 (S.min'_mem hne)
  have hq0 : (0 : ℝ) < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h] at hk0; simp at hk0; linarith
    · exact_mod_cast h
  set A : ℝ := 1 / ((q : ℝ) * 2 ^ (k0 + 1)) ^ η
  have hterm : ∀ k ∈ S, 1 / ((q : ℝ) * 2 ^ (k + 1)) ^ η = A * r ^ (k - k0) := by
    intro k hk
    have hle : k0 ≤ k := S.min'_le k hk
    have e : (q : ℝ) * 2 ^ (k + 1) = (q * 2 ^ (k0 + 1)) * 2 ^ (k - k0) := by
      rw [mul_assoc, ← pow_add]; congr 2; omega
    have hpow : ((2 : ℝ) ^ (k - k0)) ^ η = ((2 : ℝ) ^ η) ^ (k - k0) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), mul_comm]
    rw [e, Real.mul_rpow (by positivity) (by positivity), hpow, hr, one_div_pow]
    simp only [A]
    rw [one_div_mul_one_div]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hinj : Set.InjOn (fun k => k - k0) (S : Set ℕ) := by
    intro a ha b hb h
    have := S.min'_le a ha
    have := S.min'_le b hb
    simp only at h
    omega
  rw [← Finset.sum_image (f := fun j => r ^ j) hinj]
  have hg := geom_finset_le r hr0 hr1 (S.image fun k => k - k0)
  have hA : A ≤ 1 / T ^ η := one_div_le_one_div_of_le (by positivity)
    (Real.rpow_le_rpow hT.le hk0 hη.le)
  have hA0 : 0 ≤ A := by positivity
  calc A * ∑ j ∈ S.image (fun k => k - k0), r ^ j ≤ A * (1 - r)⁻¹ := by gcongr
    _ ≤ (1 / T ^ η) * (1 - r)⁻¹ := by gcongr
    _ = _ := by ring

lemma remMaj_le (δ : ℝ) (hδ : 0 < δ) (q : ℕ) (hq : 1 ≤ q) (N G : ℝ) (hN : 0 < N)
    (hqG : (q : ℝ) ≤ G) (hT : 64 * Real.pi * N ≤ G) :
    remMaj q N G ≤ 3 * (16 * Real.pi) ^ 2 * N ^ 3 / (64 * Real.pi * N) ^ 2 * (1 / G ^ (1 : ℝ)) +
      (16 * Real.pi) ^ 2 * (4 / ((δ / 2) * Real.log 2) + 14) * N ^ 2 / q *
        (1 / G ^ (1 - δ / 2)) := by
  have hpi := Real.pi_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hG : 0 < G := by have : 0 < 64 * Real.pi * N := by positivity
                        linarith
  set c : ℝ := 4 / ((δ / 2) * Real.log 2) + 14 with hc
  have hL := lsLam_le_rpow δ hδ q hq G hqG
  rw [← hc] at hL
  have hGη : G ^ (1 - δ / 2) = G / G ^ (δ / 2) := by rw [Real.rpow_sub hG, Real.rpow_one]
  have hGp : 0 < G ^ (δ / 2) := by positivity
  rw [Real.rpow_one, hGη]
  have e : remMaj q N G = 3 * (16 * Real.pi) ^ 2 * N ^ 3 * (1 / G ^ 2) * (1 / G) +
      (16 * Real.pi) ^ 2 * N ^ 2 / q * (lsLam q G / G) := by
    unfold remMaj; field_simp
  rw [e]
  have h1 : 1 / G ^ 2 ≤ 1 / (64 * Real.pi * N) ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hT 2)
  have h2 : lsLam q G / G ≤ c * (1 / (G / G ^ (δ / 2))) := by
    rw [one_div_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right hL hG.le
  have e2 : 3 * (16 * Real.pi) ^ 2 * N ^ 3 / (64 * Real.pi * N) ^ 2 * (1 / G) =
      3 * (16 * Real.pi) ^ 2 * N ^ 3 * (1 / (64 * Real.pi * N) ^ 2) * (1 / G) := by ring
  have e3 : (16 * Real.pi) ^ 2 * c * N ^ 2 / q * (1 / (G / G ^ (δ / 2))) =
      (16 * Real.pi) ^ 2 * N ^ 2 / q * (c * (1 / (G / G ^ (δ / 2)))) := by ring
  rw [e2, e3]
  gcongr

lemma rpow_half_le (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N : ℝ) (hN : 1 / 2 ≤ N) :
    N ^ 2 / (64 * Real.pi * N) ^ (1 - δ / 2) ≤
      2 / (64 * Real.pi) ^ (1 - δ / 2) * N ^ (1 + δ) := by
  have hpi := Real.pi_pos
  have hN0 : 0 < N := by linarith
  have hp : 0 < (64 * Real.pi) ^ (1 - δ / 2) := by positivity
  rw [Real.mul_rpow (by positivity) hN0.le]
  have e2 : N ^ 2 = N ^ (1 + δ / 2) * N ^ (1 - δ / 2) := by
    rw [← Real.rpow_add hN0, show 1 + δ / 2 + (1 - δ / 2) = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hNη : 0 < N ^ (1 - δ / 2) := by positivity
  have e3 : N ^ (1 + δ) = N ^ (1 + δ / 2) * N ^ (δ / 2) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have h4 : (1 / 2 : ℝ) ≤ N ^ (δ / 2) := by
    have h1 : ((1 : ℝ) / 2) ^ (1 : ℝ) ≤ (1 / 2) ^ (δ / 2) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h2 : ((1 : ℝ) / 2) ^ (δ / 2) ≤ N ^ (δ / 2) := Real.rpow_le_rpow (by norm_num) hN (by linarith)
    rw [Real.rpow_one] at h1
    linarith
  have h5 : 0 ≤ N ^ (1 + δ / 2) := by positivity
  rw [e2, e3, mul_div_mul_comm, div_self hNη.ne', mul_one]
  rw [div_le_iff₀ hp]
  have : N ^ (1 + δ / 2) ≤ 2 * (N ^ (1 + δ / 2) * N ^ (δ / 2)) := by nlinarith
  calc N ^ (1 + δ / 2) ≤ 2 * (N ^ (1 + δ / 2) * N ^ (δ / 2)) := this
    _ = 2 / (64 * Real.pi) ^ (1 - δ / 2) * (N ^ (1 + δ / 2) * N ^ (δ / 2)) *
        (64 * Real.pi) ^ (1 - δ / 2) := by field_simp

theorem remSum_le (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 1 ≤ q → ∀ N : ℝ, 1 / 2 ≤ N → ∀ S : Finset ℕ,
      (∀ k ∈ S, 64 * Real.pi * N ≤ (q : ℝ) * 2 ^ (k + 1)) →
      ∑ k ∈ S, remMaj q N ((q : ℝ) * 2 ^ (k + 1)) ≤ C * (1 + N ^ (1 + δ) / q) := by
  have hpi := Real.pi_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := 4 / ((δ / 2) * Real.log 2) + 14 with hc
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  set η : ℝ := 1 - δ / 2 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set K1 : ℝ := (1 - 1 / (2 : ℝ) ^ (1 : ℝ))⁻¹ with hK1
  set Kη : ℝ := (1 - 1 / (2 : ℝ) ^ η)⁻¹ with hKη
  have hK10 : 0 ≤ K1 := by
    rw [hK1, Real.rpow_one]; norm_num
  have hKη0 : 0 ≤ Kη := by
    have : 1 < (2 : ℝ) ^ η := Real.one_lt_rpow (by norm_num) hη0
    have : 1 / (2 : ℝ) ^ η < 1 := by rw [div_lt_one (by linarith)]; exact this
    rw [hKη]; exact inv_nonneg.mpr (by linarith)
  set A : ℝ := 3 * (16 * Real.pi) ^ 2 * K1 / (64 * Real.pi) ^ 3 with hA
  set B : ℝ := (16 * Real.pi) ^ 2 * c * Kη * (2 / (64 * Real.pi) ^ η) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨A + B, by positivity, fun q hq N hN S hS => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hN0 : 0 < N := by linarith
  set T := 64 * Real.pi * N with hT
  have hT0 : 0 < T := by positivity
  have hterm : ∀ k ∈ S, remMaj q N ((q : ℝ) * 2 ^ (k + 1)) ≤
      3 * (16 * Real.pi) ^ 2 * N ^ 3 / T ^ 2 * (1 / ((q : ℝ) * 2 ^ (k + 1)) ^ (1 : ℝ)) +
      (16 * Real.pi) ^ 2 * c * N ^ 2 / q * (1 / ((q : ℝ) * 2 ^ (k + 1)) ^ η) := by
    intro k hk
    have h2 : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
    exact remMaj_le δ hδ q hq N _ hN0 (by nlinarith) (hS k hk)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have s1 := inv_dyadic_sum 1 one_pos q T hT0 S hS
  have s2 := inv_dyadic_sum η hη0 q T hT0 S hS
  rw [← hK1] at s1
  rw [← hKη] at s2
  have ha0 : 0 ≤ 3 * (16 * Real.pi) ^ 2 * N ^ 3 / T ^ 2 := by positivity
  have hb0 : 0 ≤ (16 * Real.pi) ^ 2 * c * N ^ 2 / q := by positivity
  have p1 : 3 * (16 * Real.pi) ^ 2 * N ^ 3 / T ^ 2 * (K1 * (1 / T ^ (1 : ℝ))) = A := by
    rw [Real.rpow_one, hA, hT]; field_simp
  have hNr := rpow_half_le δ hδ hδ1 N hN
  rw [← hη, ← hT] at hNr
  have p2 : (16 * Real.pi) ^ 2 * c * N ^ 2 / q * (Kη * (1 / T ^ η)) ≤ B * (N ^ (1 + δ) / q) := by
    calc (16 * Real.pi) ^ 2 * c * N ^ 2 / q * (Kη * (1 / T ^ η))
        = (16 * Real.pi) ^ 2 * c * Kη / q * (N ^ 2 / T ^ η) := by ring
      _ ≤ (16 * Real.pi) ^ 2 * c * Kη / q * (2 / (64 * Real.pi) ^ η * N ^ (1 + δ)) := by
          gcongr
      _ = B * (N ^ (1 + δ) / q) := by rw [hB]; ring
  have hNq : 0 ≤ N ^ (1 + δ) / q := by positivity
  calc 3 * (16 * Real.pi) ^ 2 * N ^ 3 / T ^ 2 *
        ∑ k ∈ S, 1 / ((q : ℝ) * 2 ^ (k + 1)) ^ (1 : ℝ) +
      (16 * Real.pi) ^ 2 * c * N ^ 2 / q * ∑ k ∈ S, 1 / ((q : ℝ) * 2 ^ (k + 1)) ^ η
      ≤ 3 * (16 * Real.pi) ^ 2 * N ^ 3 / T ^ 2 * (K1 * (1 / T ^ (1 : ℝ))) +
        (16 * Real.pi) ^ 2 * c * N ^ 2 / q * (Kη * (1 / T ^ η)) := by gcongr
    _ ≤ A + B * (N ^ (1 + δ) / q) := by rw [p1]; linarith
    _ ≤ (A + B) * (1 + N ^ (1 + δ) / q) := by nlinarith

lemma rem_modulus_dyadic {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hll : LowerLeftDvd q σ) {γ : ℝ}
    (hγ : γ ∈ modulusSet q σ σ) :
    (q : ℝ) * 2 ^ (Nat.log 2 ⌊γ / q⌋₊) ≤ γ ∧ γ ≤ (q : ℝ) * 2 ^ (Nat.log 2 ⌊γ / q⌋₊ + 1) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨z, hz1, hz⟩ := modulus_eq_mul hll hγ
  subst hz
  have hfl : ⌊(q : ℝ) * z / q⌋₊ = z := by
    rw [mul_div_cancel_left₀ _ hq0.ne', Nat.floor_natCast]
  rw [hfl]
  have h1 : 2 ^ Nat.log 2 z ≤ z := Nat.pow_log_le_self 2 (by omega)
  have h2 : z < 2 ^ (Nat.log 2 z + 1) := Nat.lt_pow_succ_log_self (by norm_num) z
  have h1r : (2 : ℝ) ^ Nat.log 2 z ≤ z := by exact_mod_cast h1
  have h2r : (z : ℝ) ≤ 2 ^ (Nat.log 2 z + 1) := by exact_mod_cast h2.le
  constructor
  · exact mul_le_mul_of_nonneg_left h1r hq0.le
  · exact mul_le_mul_of_nonneg_left h2r hq0.le

end HoloRem

open HoloRem

theorem remBlock_proved (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q σ μ, LichtmanCusp q σ μ → ∀ N : ℝ, 1 / 2 ≤ N →
      ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ a : ℕ → ℂ,
      ∀ F : Finset (modulusSet q σ σ), (∀ γ ∈ F, 64 * Real.pi * N < (γ : ℝ)) →
        ‖∑ γ ∈ F, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
            ((((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
              remW ℓ m n γ)‖ ≤
          C * (1 + μ * N ^ (1 + δ)) * l2sq N a := by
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
      remMaj q N ((q : ℝ) * 2 ^ (k + 1)) * l2sq N a := by
    intro k hk
    refine remBlock1 hq hσ hll hdi _ (by positivity) ?_ N hN ?_ ℓ hℓ a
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
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (hC q hq N hN _ hS) hl).trans (le_of_eq ?_)
  ring

end Goldbach1745928.V7.Spectral
