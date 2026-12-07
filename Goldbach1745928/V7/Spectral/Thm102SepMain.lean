import Goldbach1745928.V7.Spectral.Thm102SepBlk

/-!
# Spectral layer, Theorem 10.2: the separation identity (owner: yuju)

`quintDual_sep` (plan step (c), notes/yuju.md wave 10), assembled from `norm_slice`,
`u_expansion`, `v_expansion`, `quintDual_eq_E`, `term_hasSum` and `blk_expand`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma rpow_four_eq {y e : ℝ} (hy : 0 ≤ y) : (y ^ (2 * e)) ^ 4 = y ^ (8 * e) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num; ring_nf

lemma rpow_five_eq {y e : ℝ} (hy : 0 ≤ y) : (y ^ (2 * e)) ^ 5 = y ^ (10 * e) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num; ring_nf

lemma summable_sq_of_cube {α : ℤ → ℂ} (h : Summable (fun j : ℤ => ‖α j‖ * (1 + |(j : ℝ)|) ^ 3)) :
    Summable (fun j : ℤ => ‖α j‖ * (1 + |(j : ℝ)|) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) h
  have h1 : (1 : ℝ) ≤ 1 + |(j : ℝ)| := by linarith [abs_nonneg (j : ℝ)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 (by norm_num)) (norm_nonneg _)

/-- **Separation identity** (plan step (c)).  For a Theorem 1.8 product weight and `b`
supported on `n ∈ (N/2, N]`, `quintDual` is an absolutely convergent combination of the
Kuznetsov-ready forms `blk` with coefficients `α_j β_k`, where
`∑|α_j|(1+|j|)³ ≪ (∑_{p≤5} B(p e₀)) (2C)^{5ε₀}` and `∑|β_k|(1+|k|)³ ≪ D (2X)^{10ε₀}`,
`X = |a|CDNRS`. -/
theorem quintDual_sep : ∃ Ku : ℝ, 0 ≤ Ku ∧
    ∀ (C D N R S ε0 : ℝ) (B : (Fin 5 → ℕ) → ℝ), 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S →
    0 < ε0 → ε0 ≤ 1 / 2 →
    ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b → DyadicN N b →
    ∀ g : (Fin 5 → ℝ) → ℂ, Thm18Weight C D ε0 B g → IsProdWeight g →
    ∀ a : ℤ, a ≠ 0 → ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) →
    ∀ M : ℝ, 1 / 2 ≤ M →
      M ≤ C * S / D * (|(a : ℝ)| * C * D * N * R * S) ^ (2 * ε0) →
    ∃ α β : ℤ → ℂ, ∃ w : ℝ → ℝ → ℝ → ℂ, (∀ x y z, ‖w x y z‖ ≤ 1) ∧
      Summable (fun j : ℤ => ‖α j‖ * (1 + |(j : ℝ)|) ^ 3) ∧
      ∑' j : ℤ, ‖α j‖ * (1 + |(j : ℝ)|) ^ 3 ≤
        Ku * (∑ p ∈ range 6, B (Pi.single 0 p)) * (2 * C) ^ (5 * ε0) ∧
      Summable (fun k : ℤ => ‖β k‖ * (1 + |(k : ℝ)|) ^ 3) ∧
      ∑' k : ℤ, ‖β k‖ * (1 + |(k : ℝ)|) ^ 3 ≤
        Ku * D * (2 * (|(a : ℝ)| * C * D * N * R * S)) ^ (10 * ε0) ∧
      HasSum (fun p : ℤ × ℤ => α p.1 * β p.2 *
          ∑ ℓ ∈ range 3, ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
            (Real.sqrt r : ℂ) *
              blk r s (sgn * a) M N (phaseM p.1 p.2)
                (fun n => phaseN b w (sgn * a) a C M N p.1 p.2 ℓ r s n)
                (psiT (om * (p.2 - p.1)) (Z0 a C M N r s * 2 ^ ℓ)))
        (quintDual sgn a C M N R S b g) := by
  obtain ⟨Ku, hKu0, hU⟩ := u_expansion
  obtain ⟨Kv, hKv0, hV⟩ := v_expansion
  set c0 : ℝ := 81 * (4 * Real.pi) with hc0
  have hc0pos : 0 < c0 := by positivity
  refine ⟨max Ku (Kv * c0 ^ 5), le_max_of_le_left hKu0, ?_⟩
  intro C D N R S ε0 B hC hD hN hR hS hε0 hε01 b hb hbd g hg hp a ha sgn hsgn M hM hMle
  obtain ⟨u, v, w, hu, hv, husupp, hvsupp, hv1, hw1, hgform, hud⟩ :=
    norm_slice hg hp (by linarith)
  set X : ℝ := |(a : ℝ)| * C * D * N * R * S with hXdef
  have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by
    have : (1 : ℤ) ≤ |a| := Int.one_le_abs ha
    exact_mod_cast this
  have hX2 : 1 ≤ 2 * X := by
    have h1 : 1 ≤ |(a : ℝ)| * C * D * N * R := by
      have := mul_le_mul ha1 hC zero_le_one (by linarith)
      have := mul_le_mul this hD zero_le_one (by positivity)
      have := mul_le_mul this hN zero_le_one (by positivity)
      have := mul_le_mul this hR zero_le_one (by positivity)
      simpa using this
    have : |(a : ℝ)| * C * D * N * R * (1 / 2) ≤ X :=
      mul_le_mul_of_nonneg_left hS (by linarith)
    linarith
  have hX0 : 0 ≤ X := by linarith
  have hC0 : 0 < C := by linarith
  have hS0 : 0 < S := by linarith
  obtain ⟨α, hαexp, hαs, hαb⟩ :=
    hU u hu C ε0 hC hε0.le husupp (fun p => B (Pi.single 0 p)) hud
  have hvs' : tsupport v ⊆ Set.Icc (-(2 * D)) (2 * D) := fun t ht =>
    ⟨by linarith [(hvsupp ht).1], (hvsupp ht).2⟩
  set Λ : ℝ := c0 * (2 * X) ^ (2 * ε0) with hΛ
  have hpow1 : 1 ≤ (2 * X) ^ (2 * ε0) := Real.one_le_rpow hX2 (by linarith)
  have hΛ1 : 1 ≤ Λ := by
    have : 1 ≤ c0 := by rw [hc0]; nlinarith [Real.pi_gt_three]
    nlinarith
  have hΞ : 0 < M / (S * C) := by positivity
  have hΛ' : 81 * (M / (S * C)) * (4 * Real.pi * D) ≤ Λ := by
    have hMD : M / (S * C) * D ≤ X ^ (2 * ε0) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right hMle (by linarith : (0 : ℝ) ≤ D)
      calc M * D ≤ C * S / D * X ^ (2 * ε0) * D := this
        _ = X ^ (2 * ε0) * (S * C) := by field_simp
    have hXX : X ^ (2 * ε0) ≤ (2 * X) ^ (2 * ε0) :=
      Real.rpow_le_rpow hX0 (by linarith) (by linarith)
    calc 81 * (M / (S * C)) * (4 * Real.pi * D) = c0 * (M / (S * C) * D) := by
          rw [hc0]; ring
      _ ≤ c0 * (2 * X) ^ (2 * ε0) := by
          exact mul_le_mul_of_nonneg_left (hMD.trans hXX) hc0pos.le
  obtain ⟨β, hβexp, hβs, hβb⟩ :=
    hV v hv.continuous D (by linarith) hvs' hv1 sgn hsgn (M / (S * C)) Λ hΞ hΛ1 hΛ'
  have hBnn : 0 ≤ (∑ p ∈ range 6, B (Pi.single 0 p)) * (2 * C) ^ (5 * ε0) :=
    mul_nonneg (Finset.sum_nonneg fun p _ => B_nonneg hg _) (by positivity)
  refine ⟨α, β, w, hw1, hαs, ?_, hβs, ?_, ?_⟩
  · calc _ ≤ Ku * ((∑ p ∈ range 6, B (Pi.single 0 p)) * (2 * C) ^ (5 * ε0)) := hαb
      _ ≤ max Ku (Kv * c0 ^ 5) * ((∑ p ∈ range 6, B (Pi.single 0 p)) * (2 * C) ^ (5 * ε0)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hBnn
      _ = _ := by ring
  · have hD0 : 0 ≤ D * (2 * X) ^ (10 * ε0) := by positivity
    calc _ ≤ Kv * (D * Λ ^ 5) := hβb
      _ = Kv * c0 ^ 5 * (D * (2 * X) ^ (10 * ε0)) := by
          rw [hΛ, mul_pow, rpow_five_eq (by linarith)]; ring
      _ ≤ max Ku (Kv * c0 ^ 5) * (D * (2 * X) ^ (10 * ε0)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hD0
      _ = _ := by ring
  · have hM0 : 0 < M := by linarith
    have hN0 : 0 < N := by linarith
    rw [quintDual_eq_E sgn a ha hC0 hM0.le hN0.le hb hbd hgform husupp]
    rw [show _ = _ from funext (blk_expand α β b w sgn a ha hsgn (R := R) (S := S) hC0 hM0 hN0)]
    refine hasSum_sum fun ℓ hℓ => hasSum_sum fun r hr => hasSum_sum fun s hs =>
      hasSum_sum fun m hm => hasSum_sum fun n hn => hasSum_sum fun c hc => ?_
    have hαs2 := summable_sq_of_cube hαs
    have hβs2 := summable_sq_of_cube hβs
    have hs' := (Finset.mem_filter.mp hs).1
    have hc0 : 0 < c := (Finset.mem_Icc.mp (Finset.mem_filter.mp hc).1).1
    have ht := (term_hasSum a ha hC0 hM0 hN0 hS0 (u := u)
      (F := fun ξ => Thm102P.ft v ((sgn : ℝ) * ξ)) hαexp hβexp hαs2 hβs2
      (pos_of_mem_dyadic hr) hs' hc0 (Finset.mem_range.mp hℓ) hm hn).mul_left
      (b n r s * w n r s * (1 / ((s : ℂ) * c)) *
        kloosterman ((m * invMod r (s * c) : ℕ) : ℤ) (sgn * a * n) (s * c))
    convert ht using 1
    all_goals first
      | rfl
      | (simp only [Ee, xx]; ring)

end Thm102S

end Goldbach1745928.V7.Spectral
