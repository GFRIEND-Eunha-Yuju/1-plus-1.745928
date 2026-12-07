import Goldbach1745928.V7.Spectral.LargeSieveP3Main

/-!
# P3 for the full range (spec1)

Split `Mu ⊆ [N, 2N]` into `P = ⌊c|θ'|⌋ + 1` pieces of length `ℓ = N/(c|θ'|)`; on each piece
the spread condition of `p3_main` holds, and Cauchy–Schwarz over the pieces costs `P`.
-/

open Finset

namespace Goldbach1745928.V7.Spectral.P3

lemma P3form_fiber (c : ℕ) (θ' : ℝ) (Mu Mv : Finset ℤ) (u v : ℤ → ℂ) (key : ℤ → ℕ) (P : ℕ)
    (hkey : ∀ m ∈ Mu, key m < P) :
    P3form c θ' Mu Mv u v = ∑ i ∈ range P, P3form c θ' (Mu.filter (key · = i)) Mv u v := by
  unfold P3form
  rw [← sum_fiberwise_of_maps_to (g := key) (t := range P) (fun m hm => mem_range.2 (hkey m hm))]

lemma norm_sum_sq_le (P : ℕ) (f : ℕ → ℂ) :
    ‖∑ i ∈ range P, f i‖ ^ 2 ≤ P * ∑ i ∈ range P, ‖f i‖ ^ 2 := by
  have h := sq_sum_le_card_mul_sum_sq (s := range P) (f := fun i => ‖f i‖)
  simp only [card_range] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h

lemma sqrt_sub_le_of_close {N : ℝ} (hN : 0 < N) {m1 m2 : ℤ} (h1 : N ≤ m1) (h2 : N ≤ m2) :
    |Real.sqrt m1 - Real.sqrt m2| ≤ |(m1 : ℝ) - m2| / (2 * Real.sqrt N) := by
  have p1 : (0 : ℝ) ≤ m1 := by linarith
  have p2 : (0 : ℝ) ≤ m2 := by linarith
  have hs1 := Real.sqrt_le_sqrt h1
  have hs2 := Real.sqrt_le_sqrt h2
  have hsN := Real.sqrt_pos.2 hN
  have hid : ((m1 : ℝ) - m2) = (Real.sqrt m1 - Real.sqrt m2) * (Real.sqrt m1 + Real.sqrt m2) := by
    nlinarith [Real.sq_sqrt p1, Real.sq_sqrt p2]
  rw [hid, abs_mul, abs_of_pos (by linarith : 0 < Real.sqrt m1 + Real.sqrt m2),
    le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- **P3, full range**: `Mu, Mv ⊆ [N, 2N]`, any `θ' ≠ 0`; constant loss `⌊c|θ'|⌋ + 1`. -/
theorem p3_full (A : ℕ) : ∃ K : ℝ, 0 < K ∧ ∀ {N : ℝ}, 20 * ((A : ℝ) + 2) ≤ N → 80 ≤ N →
    ∀ (c : ℕ), 0 < c → ∀ {θ' : ℝ}, θ' ≠ 0 → ∀ {Mu Mv : Finset ℤ},
    (∀ m ∈ Mu, N ≤ m ∧ (m : ℝ) ≤ 2 * N) → (∀ n ∈ Mv, N ≤ n ∧ (n : ℝ) ≤ 2 * N) →
    ∀ (u v : ℤ → ℂ),
    ‖P3form c θ' Mu Mv u v‖ ^ 2 ≤ ((⌊c * |θ'|⌋₊ : ℝ) + 1) *
      ((∑ n ∈ Mv, ‖v n‖ ^ 2) * (∑ m ∈ Mu, ‖u m‖ ^ 2) *
      ((Mu.card : ℝ) * ((c : ℝ) ^ 2 * (3 * N * K * (K * c / N) ^ A)) +
        (3 * (3 * N) * (∑ e ∈ c.divisors, (e : ℝ)) +
          6 * (c.divisors.card : ℝ) * Real.sqrt (3 * N * (8 * K * N / θ' ^ 2))))) := by
  obtain ⟨K, hK, hmain⟩ := p3_main A
  refine ⟨K, hK, ?_⟩
  intro N hNA hN c hc θ' hθ Mu Mv hMu hMv u v
  have hN0 : 0 < N := by linarith
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hθa : 0 < |θ'| := abs_pos.2 hθ
  set ℓ := N / (c * |θ'|) with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  set key : ℤ → ℕ := fun m => ⌊((m : ℝ) - N) / ℓ⌋₊
  set P := ⌊c * |θ'|⌋₊ + 1
  have hkey : ∀ m ∈ Mu, key m < P := by
    intro m hm
    have h := hMu m hm
    have : ((m : ℝ) - N) / ℓ ≤ c * |θ'| := by
      rw [div_le_iff₀ hℓ0, hℓ]; field_simp; linarith
    exact Nat.lt_succ_of_le (Nat.floor_le_floor this)
  set B := fun (S : Finset ℤ) => (S.card : ℝ) * ((c : ℝ) ^ 2 * (3 * N * K * (K * c / N) ^ A)) +
        (3 * (3 * N) * (∑ e ∈ c.divisors, (e : ℝ)) +
          6 * (c.divisors.card : ℝ) * Real.sqrt (3 * N * (8 * K * N / θ' ^ 2)))
  have hpiece : ∀ i ∈ range P, ‖P3form c θ' (Mu.filter (key · = i)) Mv u v‖ ^ 2 ≤
      (∑ n ∈ Mv, ‖v n‖ ^ 2) * (∑ m ∈ Mu.filter (key · = i), ‖u m‖ ^ 2) * B Mu := by
    intro i _
    have hMi : ∀ m ∈ Mu.filter (key · = i), N ≤ m ∧ (m : ℝ) ≤ 2 * N :=
      fun m hm => hMu m (mem_filter.1 hm).1
    have hlo : ∀ m ∈ Mu.filter (key · = i), ⌊N⌋ ≤ m ∧ m ≤ ⌊N⌋ + (⌈N⌉₊ + 1 : ℕ) := by
      intro m hm
      obtain ⟨h1, h2⟩ := hMi m hm
      have a1 : ⌊N⌋ ≤ m := Int.floor_le_iff.2 (by linarith)
      have a2 : (m : ℝ) ≤ ⌊N⌋ + (⌈N⌉₊ + 1 : ℕ) := by
        have := Int.lt_floor_add_one N
        have := Nat.le_ceil N
        push_cast; linarith
      exact ⟨a1, by exact_mod_cast a2⟩
    have hsp : ∀ m1 ∈ Mu.filter (key · = i), ∀ m2 ∈ Mu.filter (key · = i),
        |θ'| * |Real.sqrt m1 - Real.sqrt m2| ≤ Real.sqrt N / (2 * c) := by
      intro m1 hm1 m2 hm2
      obtain ⟨hm1M, hk1⟩ := mem_filter.1 hm1
      obtain ⟨hm2M, hk2⟩ := mem_filter.1 hm2
      have q1 := hMu m1 hm1M
      have q2 := hMu m2 hm2M
      have r1 := (Nat.floor_eq_iff (div_nonneg (by linarith) hℓ0.le)).1 hk1
      have r2 := (Nat.floor_eq_iff (div_nonneg (by linarith) hℓ0.le)).1 hk2
      have hd : |(m1 : ℝ) - m2| ≤ ℓ := by
        have e : ((m1 : ℝ) - m2) / ℓ = ((m1 : ℝ) - N) / ℓ - ((m2 : ℝ) - N) / ℓ := by ring
        have : |((m1 : ℝ) - m2) / ℓ| ≤ 1 := by rw [e, abs_le]; constructor <;> linarith
        rwa [abs_div, abs_of_pos hℓ0, div_le_one hℓ0] at this
      have hsN := Real.sqrt_pos.2 hN0
      calc |θ'| * |Real.sqrt m1 - Real.sqrt m2| ≤ |θ'| * (ℓ / (2 * Real.sqrt N)) :=
            mul_le_mul_of_nonneg_left ((sqrt_sub_le_of_close hN0 q1.1 q2.1).trans
              (div_le_div_of_nonneg_right hd (by positivity))) hθa.le
        _ = (N / Real.sqrt N) / (2 * c) := by rw [hℓ]; field_simp
        _ = Real.sqrt N / (2 * c) := by
            rw [show N / Real.sqrt N = Real.sqrt N by
              rw [div_eq_iff hsN.ne', Real.mul_self_sqrt hN0.le]]
    refine (hmain hNA hN c hc hθ hlo hMi hMv hsp u v).trans ?_
    simp only [B]
    gcongr
    exact filter_subset _ _
  rw [P3form_fiber c θ' Mu Mv u v key P hkey]
  refine (norm_sum_sq_le P _).trans ?_
  have hfib : ∑ i ∈ range P, ∑ m ∈ Mu.filter (key · = i), ‖u m‖ ^ 2 = ∑ m ∈ Mu, ‖u m‖ ^ 2 :=
    sum_fiberwise_of_maps_to (fun m hm => mem_range.2 (hkey m hm)) _
  have hP : (P : ℝ) = (⌊c * |θ'|⌋₊ : ℝ) + 1 := by push_cast [P]; ring
  calc (P : ℝ) * ∑ i ∈ range P, ‖P3form c θ' (Mu.filter (key · = i)) Mv u v‖ ^ 2
      ≤ P * ∑ i ∈ range P, (∑ n ∈ Mv, ‖v n‖ ^ 2) * (∑ m ∈ Mu.filter (key · = i), ‖u m‖ ^ 2) *
          B Mu := by gcongr with i hi; exact hpiece i hi
    _ = _ := by rw [← sum_mul, ← mul_sum, hfib, hP]

end Goldbach1745928.V7.Spectral.P3
