import Goldbach1745928.V7.Spectral.ExceptionalKuz
import Goldbach1745928.V7.Spectral.ExceptionalDyadicInt
import Goldbach1745928.V7.Spectral.ExceptionalAbs

/-!
# Exceptional spectrum: bounds for the regular, holomorphic and Eisenstein parts
(owner: spec2)

Given pointwise bounds for the Bessel transforms of `φ` and large-sieve bounds, the
Maass-regular, holomorphic and Eisenstein parts of the bilinear Kuznetsov formula are
`≪ (A₀ + A) L (1 + V)`.
-/

noncomputable section

open Complex Finset ComplexConjugate MeasureTheory
open scoped ENNReal Classical

namespace Goldbach1745928.V7.Spectral

lemma bessel_tail {Cv Y x : ℝ} (hCv : 0 ≤ Cv) (_hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (hx : 1 ≤ x) :
    Cv * (x ^ (-(5 / 2 : ℝ)) + Y / x ^ 3) ≤ 2 * Cv / (x ^ 2 * Real.sqrt x) := by
  have hx0 : 0 < x := by linarith
  rw [rpow_neg_five_halves hx0]
  have hs : Real.sqrt x ≤ x := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hsp : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have h3 : Y / x ^ 3 ≤ 1 / (x ^ 2 * Real.sqrt x) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : x ^ 2 * Real.sqrt x ≤ x ^ 3 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_left hs (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hY1 (by positivity : (0 : ℝ) ≤ x ^ 2 * Real.sqrt x)]
  rw [mul_div_assoc]
  calc Cv * (1 / (x ^ 2 * Real.sqrt x) + Y / x ^ 3)
      ≤ Cv * (1 / (x ^ 2 * Real.sqrt x) + 1 / (x ^ 2 * Real.sqrt x)) := by gcongr
    _ = 2 * (Cv * (1 / (x ^ 2 * Real.sqrt x))) := by ring
    _ = _ := by ring

lemma kappa_real {q : ℕ} (D : SpectralData q) (j : D.MaassIdx) (hj : ¬ D.IsExceptional j) :
    D.κ j = ((D.κ j).re : ℂ) ∧ 0 ≤ (D.κ j).re ∧ ‖D.κ j‖ = (D.κ j).re := by
  unfold SpectralData.IsExceptional at hj
  rcases D.κ_spec j with ⟨h0, h1⟩ | ⟨_, h2, _⟩
  · have e : D.κ j = ((D.κ j).re : ℂ) := Complex.ext (by simp) (by simp [h0])
    refine ⟨e, h1, ?_⟩
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1]; simp
  · exact absurd h2 hj

/-- Regular Maass spectrum. -/
theorem maass_reg_bound {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R)
    (N : ℝ) (a : ℕ → ℂ) (φ : ℝ → ℂ) {A0 A Lc V : ℝ} (hA0 : 0 ≤ A0) (hA : 0 ≤ A)
    (hLc : 0 ≤ Lc) (hV : 0 ≤ V)
    (h1 : ∀ r : ℝ, ‖T.hat φ r‖ ≤ A0)
    (h2 : ∀ r : ℝ, 1 ≤ |r| → ‖T.hat φ r‖ ≤ A / (|r| ^ 2 * Real.sqrt |r|))
    (hLS : ∀ K : ℝ, 1 ≤ K → ∀ F : Finset D.MaassIdx,
      ∑ j ∈ F.filter (fun j => ‖D.κ j‖ ≤ K),
        ‖linF N a (fun n => D.ρ j σ n)‖ ^ 2 / ‖Complex.cosh (Real.pi * D.κ j)‖ ≤
          Lc * (K ^ 2 * (1 + V)))
    (G : Finset D.MaassIdx) :
    ∑ j ∈ G.filter (fun j => ¬ D.IsExceptional j), ‖maassB D T σ N a φ j‖ ≤
      (A0 + 16 * A) * Lc * (1 + V) := by
  set G' := G.filter (fun j => ¬ D.IsExceptional j)
  have heq : ∀ j ∈ G', ‖maassB D T σ N a φ j‖ =
      (‖linF N a (fun n => D.ρ j σ n)‖ ^ 2 / ‖Complex.cosh (Real.pi * D.κ j)‖) *
        ‖T.hat φ ((D.κ j).re : ℂ)‖ := by
    intro j hj
    have := (kappa_real D j (Finset.mem_filter.mp hj).2).1
    unfold maassB
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [congrArg (T.hat φ) this]
    ring
  rw [Finset.sum_congr rfl heq]
  have e : (A0 + 16 * A) * Lc * (1 + V) = (A0 + 16 * A) * (Lc * (1 + V)) * (1 + 0) := by ring
  rw [e]
  refine dyadic_combine G' (fun j => ‖D.κ j‖) _ _ (fun j _ => by positivity) hA0 hA
    (by positivity) le_rfl
    (fun j _ _ => h1 _) (fun j hj hk => ?_) (fun K hK => (hLS K hK G').trans (le_of_eq (by ring)))
  have hr := kappa_real D j (Finset.mem_filter.mp hj).2
  rw [hr.2.2] at hk ⊢
  have := h2 (D.κ j).re (by rwa [abs_of_nonneg hr.2.1])
  rwa [abs_of_nonneg hr.2.1] at this

/-- Holomorphic spectrum. -/
theorem holo_bound {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R)
    (N : ℝ) (a : ℕ → ℂ) (φ : ℝ → ℂ) {A Lc V : ℝ} (hA : 0 ≤ A) (hLc : 0 ≤ Lc) (hV : 0 ≤ V)
    (h2 : ∀ ℓ : ℕ, 1 ≤ ℓ → ‖T.tilde φ ℓ‖ ≤ A / ((ℓ : ℝ) ^ 2 * Real.sqrt ℓ))
    (hLS : ∀ K : ℝ, 1 ≤ K → ∀ G : Finset (Σ k : ℕ, Fin (D.holoDim k)),
      ∑ p ∈ G.filter (fun p => Even p.1 ∧ 2 ≤ p.1 ∧ (p.1 : ℝ) ≤ K),
        ((p.1 - 1).factorial : ℝ) / (4 * Real.pi) ^ (p.1 - 1) *
          ‖linF N a (holoCoef D σ p)‖ ^ 2 ≤ Lc * (K ^ 2 * (1 + V)))
    (G : Finset (Σ k : ℕ, Fin (D.holoDim k))) :
    ∑ p ∈ G, ‖holoB D T σ N a φ p‖ ≤ (A + 16 * A) * (4 * Lc) * (1 + V) := by
  set u : (Σ k : ℕ, Fin (D.holoDim k)) → ℝ := fun p =>
    ((p.1 - 1).factorial : ℝ) / (4 * Real.pi) ^ (p.1 - 1) * ‖linF N a (holoCoef D σ p)‖ ^ 2
    with hu
  have hu0 : ∀ p, 0 ≤ u p := fun p => by positivity
  set G' := G.filter (fun p => Even p.1 ∧ 2 ≤ p.1)
  have hsplit : ∑ p ∈ G, ‖holoB D T σ N a φ p‖ = ∑ p ∈ G', ‖holoB D T σ N a φ p‖ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · rfl
    · simp [holoB, holoWeight, h]
  have heq : ∀ p ∈ G', ‖holoB D T σ N a φ p‖ = u p * ‖T.tilde φ (p.1 - 1)‖ := by
    intro p hp
    have hv := (Finset.mem_filter.mp hp).2
    simp only [holoB, holoWeight, if_pos hv, hu]
    rw [norm_mul, norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      Complex.norm_real, Complex.norm_real, Complex.norm_natCast, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    ring
  rw [hsplit, Finset.sum_congr rfl heq]
  have e : (A + 16 * A) * (4 * Lc) * (1 + V) = (A + 16 * A) * (4 * Lc * (1 + V)) * (1 + 0) := by
    ring
  rw [e]
  refine dyadic_combine G' (fun p => (p.1 : ℝ) - 1) u _ (fun p _ => hu0 p) hA hA
    (by positivity) le_rfl (fun p hp hk => ?_) (fun p hp hk => ?_) (fun K hK => ?_)
  · have hv := (Finset.mem_filter.mp hp).2
    have hk2 : p.1 = 2 := by
      have : (p.1 : ℝ) ≤ 2 := by linarith
      have : p.1 ≤ 2 := by exact_mod_cast this
      omega
    have := h2 1 le_rfl
    rw [hk2]; simpa using this
  · have hv := (Finset.mem_filter.mp hp).2
    have hc : ((p.1 - 1 : ℕ) : ℝ) = (p.1 : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have hl : 1 ≤ p.1 - 1 := by
      have : (2 : ℝ) ≤ p.1 := by linarith
      have : 2 ≤ p.1 := by exact_mod_cast this
      omega
    have := h2 (p.1 - 1) hl
    rwa [hc] at this
  · have hsub : G'.filter (fun p => (p.1 : ℝ) - 1 ≤ K) ⊆
        G.filter (fun p => Even p.1 ∧ 2 ≤ p.1 ∧ (p.1 : ℝ) ≤ 2 * K) := by
      intro p hp
      simp only [G', Finset.mem_filter] at hp ⊢
      exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2, by linarith⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hu0 p).trans ?_
    refine (hLS (2 * K) (by linarith) G).trans (le_of_eq ?_)
    ring

/-- Eisenstein spectrum. -/
theorem eis_bound {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R)
    (N : ℝ) (a : ℕ → ℂ) (φ : ℝ → ℂ) {A0 A Lc V : ℝ} (hA0 : 0 ≤ A0) (hA : 0 ≤ A)
    (hLc : 0 ≤ Lc) (hV : 0 ≤ V)
    (h1 : ∀ r : ℝ, ‖T.hat φ r‖ ≤ A0)
    (h2 : ∀ r : ℝ, 1 ≤ |r| → ‖T.hat φ r‖ ≤ A / (|r| ^ 2 * Real.sqrt |r|))
    (hint : ∀ c, Integrable (eisB D T σ N a φ c))
    (hLS : ∀ K : ℝ, 1 ≤ K →
      ∑ c, ∫⁻ r in Set.Icc (-K) K, ENNReal.ofReal (‖linF N a (fun n => D.eis c σ n r)‖ ^ 2) ≤
        ENNReal.ofReal (Lc * (K ^ 2 * (1 + V)))) :
    ∑ c, ‖∫ r, eisB D T σ N a φ c r‖ ≤ (A0 + 16 * A) * Lc * (1 + V) := by
  have hB0 : 0 ≤ (A0 + 16 * A) * Lc * (1 + V) := by positivity
  have key : ENNReal.ofReal (∑ c, ∫ r, ‖eisB D T σ N a φ c r‖) ≤
      ENNReal.ofReal ((A0 + 16 * A) * Lc * (1 + V)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun c _ => integral_nonneg fun r => norm_nonneg _]
    have hc : ∀ c, ENNReal.ofReal (∫ r, ‖eisB D T σ N a φ c r‖) =
        ∫⁻ r, ENNReal.ofReal (‖linF N a (fun n => D.eis c σ n r)‖ ^ 2) *
          ENNReal.ofReal ‖T.hat φ r‖ := by
      intro c
      rw [ofReal_integral_eq_lintegral_ofReal (hint c).norm
        (Filter.Eventually.of_forall fun r => norm_nonneg _)]
      refine lintegral_congr fun r => ?_
      simp only [eisB]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        ENNReal.ofReal_mul (by positivity)]
    simp_rw [hc]
    have e : (A0 + 16 * A) * Lc * (1 + V) = (A0 + 16 * A) * (Lc * (1 + V)) * (1 + 0) := by ring
    rw [e]
    exact dyadic_combine_lintegral _ (fun r => ‖T.hat φ r‖) hA0 hA (by positivity) le_rfl
      (fun r _ => h1 r) h2 (fun K hK => (hLS K hK).trans (le_of_eq (by congr 1; ring)))
  have hsum := (ENNReal.ofReal_le_ofReal_iff hB0).mp key
  exact (Finset.sum_le_sum fun c _ => norm_integral_le_integral_norm _).trans hsum

end Goldbach1745928.V7.Spectral
