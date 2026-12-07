import Goldbach1745928.V7.Spectral.Thm102SliceDeriv

/-!
# Spectral layer, Theorem 10.2: the normalized product slice (owner: yuju)

For a Theorem 1.8 weight of product form, `g(x) = u(x₀) v(x₁) w(x₂,x₃,x₄)` with `u, v`
smooth, `tsupport u ⊆ (C, 2C]`, `tsupport v ⊆ (D, 2D]`, `|v| ≤ 1`, `|w| ≤ 1` and
`|u^{(p)}(c)| ≤ B(p·e₀) (c^{-p})^{1-ε₀}` (`norm_slice`).
-/

noncomputable section

open Complex Set

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma path0_contDiff (t y₂ y₃ y₄ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun c : ℝ => (![c, t, y₂, y₃, y₄] : Fin 5 → ℝ)) := by
  rw [show (fun c : ℝ => (![c, t, y₂, y₃, y₄] : Fin 5 → ℝ)) =
      fun c => ![0, t, y₂, y₃, y₄] + c • Pi.single 0 1 from funext (path0_eq t y₂ y₃ y₄)]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

lemma path1_contDiff (c y₂ y₃ y₄ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => (![c, t, y₂, y₃, y₄] : Fin 5 → ℝ)) := by
  have e : (fun t : ℝ => (![c, t, y₂, y₃, y₄] : Fin 5 → ℝ)) =
      fun t => ![c, 0, y₂, y₃, y₄] + t • Pi.single 1 1 := by
    funext t; funext i; fin_cases i <;> simp
  rw [e]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

lemma B_nonneg {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (ν : Fin 5 → ℕ) : 0 ≤ B ν := by
  have h := hg.2.2.2 ν (fun _ => 1) (fun _ => one_pos)
  simp only [Real.one_rpow, Finset.prod_const_one, mul_one] at h
  exact (norm_nonneg _).trans h

theorem norm_slice {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (hp : IsProdWeight g) (hD : 0 ≤ D) :
    ∃ u v : ℝ → ℂ, ∃ w : ℝ → ℝ → ℝ → ℂ,
      ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) v ∧
      tsupport u ⊆ Ioc C (2 * C) ∧ tsupport v ⊆ Ioc D (2 * D) ∧
      (∀ t, ‖v t‖ ≤ 1) ∧ (∀ a b c, ‖w a b c‖ ≤ 1) ∧
      (∀ x, g x = u (x 0) * v (x 1) * w (x 2) (x 3) (x 4)) ∧
      (∀ (p : ℕ) (c : ℝ), 0 < c →
        ‖iteratedDeriv p u c‖ ≤ B (Pi.single 0 p) * (c ^ (-(p : ℝ))) ^ (1 - ε0)) := by
  obtain ⟨u0, v0, w, y₂, y₃, y₄, h2, h3, h4, hw, hg5, huv⟩ := prod_slice hg hp
  by_cases hz : ∀ c t, u0 c * v0 t = 0
  · refine ⟨0, 0, w, contDiff_const, contDiff_const, by simp, by simp, by simp, hw, ?_, ?_⟩
    · intro x; rw [hg5, hz]; simp
    · intro p c hc
      have : iteratedDeriv p (0 : ℝ → ℂ) c = 0 := by
        rw [show (0 : ℝ → ℂ) = fun _ => (0 : ℂ) from rfl, iteratedDeriv_const]
        split_ifs <;> rfl
      rw [this, norm_zero]
      exact mul_nonneg (B_nonneg hg _) (Real.rpow_nonneg (Real.rpow_nonneg hc.le _) _)
  push Not at hz
  obtain ⟨c1, t1, h1⟩ := hz
  have hu1 : u0 c1 ≠ 0 := left_ne_zero_of_mul h1
  -- slices of `g`
  set s0 : ℝ → ℝ → ℂ := fun t c => g ![c, t, y₂, y₃, y₄] with hs0
  set s1 : ℝ → ℂ := fun t => g ![c1, t, y₂, y₃, y₄] with hs1
  have hts0 : ∀ t, tsupport (s0 t) ⊆ Ioc C (2 * C) := by
    intro t x hx
    have := tsupport_comp_subset_preimage g (path0_contDiff t y₂ y₃ y₄).continuous hx
    obtain ⟨a1, a2, -⟩ := hg.2.2.1 this
    exact ⟨by simpa using a1, by simpa using a2⟩
  have hts1 : tsupport s1 ⊆ Ioc D (2 * D) := by
    intro x hx
    have := tsupport_comp_subset_preimage g (path1_contDiff c1 y₂ y₃ y₄).continuous hx
    obtain ⟨-, -, a1, a2, -⟩ := hg.2.2.1 this
    exact ⟨by simpa using a1, by simpa using a2⟩
  have hv0 : v0 = fun t => (u0 c1)⁻¹ * s1 t := by
    funext t; simp only [hs1]; rw [← huv]; field_simp
  have hv0c : ContDiff ℝ (⊤ : ℕ∞) v0 := by
    rw [hv0]; exact contDiff_const.mul (hg.1.comp (path1_contDiff c1 y₂ y₃ y₄))
  have hv0s : tsupport v0 ⊆ Ioc D (2 * D) := by
    rw [hv0]; exact (tsupport_mul_subset_right).trans hts1
  have hv0cs : HasCompactSupport v0 :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
      (hv0s.trans Ioc_subset_Icc_self)
  obtain ⟨ts, hts⟩ := hv0c.continuous.norm.exists_forall_ge_of_hasCompactSupport hv0cs.norm
  set lam := v0 ts with hlam
  have hlam0 : lam ≠ 0 := by
    intro h; apply h1
    have := hts t1; rw [h, norm_zero] at this
    rw [norm_le_zero_iff.mp this, mul_zero]
  have htsD : ts ∈ Ioc D (2 * D) := hv0s (subset_tsupport _ hlam0)
  have hts_pos : 0 < ts := lt_of_le_of_lt hD htsD.1
  set u : ℝ → ℂ := fun c => u0 c * lam with hu
  set v : ℝ → ℂ := fun t => v0 t / lam with hv
  have huv' : ∀ c t, u c * v t = g ![c, t, y₂, y₃, y₄] := by
    intro c t; rw [hu, hv, ← huv]; field_simp
  have hvts : v ts = 1 := by rw [hv]; exact div_self hlam0
  have hueq : u = s0 ts := by
    funext c; simp only [hs0]; rw [← huv' c ts, hvts, mul_one]
  refine ⟨u, v, w, ?_, ?_, ?_, ?_, ?_, hw, ?_, ?_⟩
  · rw [hueq]; exact hg.1.comp (path0_contDiff ts y₂ y₃ y₄)
  · exact hv0c.mul contDiff_const
  · rw [hueq]; exact hts0 ts
  · exact (tsupport_mul_subset_left (f := v0) (g := fun _ => lam⁻¹)).trans hv0s
  · intro t
    rw [hv, norm_div, div_le_one (norm_pos_iff.mpr hlam0)]
    exact hts t
  · intro x
    rw [hg5, hu, hv]; field_simp
  · intro p c hc
    have := slice_c_deriv_bound hg h2 h3 h4 huv' p hc hts_pos
    rwa [hvts, norm_one, mul_one] at this

end Thm102S

end Goldbach1745928.V7.Spectral
