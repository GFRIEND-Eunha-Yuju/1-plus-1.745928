import Goldbach1745928.V7.Spectral.Statements
import Goldbach1745928.V7.Spectral.ExceptionalDyadic

/-!
# Spectral layer, Theorem 10.2: large sieve against Bessel weights at scale `Z` (owner: yuju)

Plan step (d5a).  If `∑_{κ_j ≤ K} u_j ≤ Lc (K² + V)` for all `K ≥ 1`, and the weights obey
Lichtman (8.8) `v_j ≤ Cb (1+|log Z|)/(1+Z)` and (8.10) `v_j ≤ Cb (κ^{-5/2} + Z/κ³)` for
`κ_j ≥ max(2Z, 1)`, then `∑ u_j v_j ≤ 64 Cb (1+|log Z|)(1 + Z + V/(1+Z)) Lc`.
This is spec2's `dyadic_combine` after rescaling `κ ↦ κ / max(2Z,1)`.
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

theorem shell_combine {ι : Type*} (G : Finset ι) (κ u v : ι → ℝ)
    (hu : ∀ j ∈ G, 0 ≤ u j) {Cb Z Lc V : ℝ} (hCb : 0 ≤ Cb)
    (hZ : 0 < Z) (hLc : 0 ≤ Lc) (hV : 0 ≤ V)
    (hv1 : ∀ j ∈ G, v j ≤ Cb * (1 + |Real.log Z|) / (1 + Z))
    (hv2 : ∀ j ∈ G, max (2 * Z) 1 ≤ κ j →
      v j ≤ Cb * (κ j ^ (-(5 / 2 : ℝ)) + Z / κ j ^ 3))
    (hLS : ∀ K : ℝ, 1 ≤ K → ∑ j ∈ G.filter (fun j => κ j ≤ K), u j ≤ Lc * (K ^ 2 + V)) :
    ∑ j ∈ G, u j * v j ≤ 64 * Cb * (1 + |Real.log Z|) * (1 + Z + V / (1 + Z)) * Lc := by
  set K0 : ℝ := max (2 * Z) 1 with hK0
  have hK01 : 1 ≤ K0 := le_max_right _ _
  have hK0Z : 2 * Z ≤ K0 := le_max_left _ _
  have hK0pos : 0 < K0 := by linarith
  have hK0le : K0 ≤ 2 * (1 + Z) := max_le (by linarith) (by linarith)
  have hK0ge : (1 + Z) / 2 ≤ K0 := by
    rcases le_total (2 * Z) 1 with h | h
    · linarith
    · linarith
  set Lg : ℝ := 1 + |Real.log Z| with hLg
  have hLg1 : 1 ≤ Lg := by have := abs_nonneg (Real.log Z); linarith
  set A0 : ℝ := Cb * Lg / (1 + Z) with hA0
  set A : ℝ := Cb * (1 / (K0 ^ 2 * Real.sqrt K0) + Z / K0 ^ 3) with hA
  have hA00 : 0 ≤ A0 := by positivity
  have hA0' : 0 ≤ A := by positivity
  have hsK0 : 1 ≤ Real.sqrt K0 := by rw [Real.one_le_sqrt]; exact hK01
  have key := dyadic_combine G (fun j => κ j / K0) u v hu hA00 hA0'
    (mul_nonneg hLc (sq_nonneg K0)) (div_nonneg hV (sq_nonneg K0))
    (fun j hj _ => hv1 j hj)
    (fun j hj h1 => by
      have hk1 : 1 ≤ κ j / K0 := h1
      have hκK : K0 ≤ κ j := by rwa [le_div_iff₀ hK0pos, one_mul] at hk1
      have hκpos : 0 < κ j := by linarith
      refine (hv2 j hj hκK).trans ?_
      set t := κ j / K0 with ht
      have ht0 : 0 < t := by linarith
      have hκt : κ j = K0 * t := by rw [ht]; field_simp
      rw [rpow_neg_five_halves hκpos, hκt, hA]
      have hst : 1 ≤ Real.sqrt t := by rw [Real.one_le_sqrt]; exact hk1
      rw [Real.sqrt_mul hK0pos.le]
      have hsq : Real.sqrt t ≤ t := by
        have := Real.sqrt_le_sqrt hk1
        nlinarith [Real.sq_sqrt ht0.le, Real.sqrt_nonneg t]
      have hpos1 : 0 < K0 ^ 2 * Real.sqrt K0 := by positivity
      have hpos2 : 0 < t ^ 2 * Real.sqrt t := by positivity
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCb
      rw [add_div]
      gcongr ?_ + ?_
      · apply le_of_eq; field_simp
      · rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : K0 ^ 3 * (t ^ 2 * Real.sqrt t) ≤ (K0 * t) ^ 3 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg t]) (by positivity)
        nlinarith [hZ.le])
    (fun K hK => by
      have h := hLS (K * K0) (by nlinarith)
      have e : G.filter (fun j => κ j / K0 ≤ K) = G.filter (fun j => κ j ≤ K * K0) := by
        refine Finset.filter_congr fun j _ => ?_
        rw [div_le_iff₀ hK0pos]
      rw [e]
      refine h.trans (le_of_eq ?_)
      field_simp)
  refine key.trans ?_
  -- numerics
  have e1 : (A0 + 16 * A) * (Lc * K0 ^ 2) * (1 + V / K0 ^ 2) =
      (A0 * K0 ^ 2 + 16 * A * K0 ^ 2 + A0 * V + 16 * A * V) * Lc := by
    field_simp; ring
  rw [e1]
  have b1 : A0 * K0 ^ 2 ≤ 4 * Cb * Lg * (1 + Z) := by
    rw [hA0, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    have : K0 ^ 2 ≤ 4 * (1 + Z) ^ 2 := by nlinarith
    have hCL : 0 ≤ Cb * Lg := by positivity
    nlinarith
  have b2 : 16 * A * K0 ^ 2 ≤ 24 * Cb := by
    rw [hA]
    have h1 : 1 / (K0 ^ 2 * Real.sqrt K0) * K0 ^ 2 ≤ 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      nlinarith [sq_nonneg K0]
    have h2 : Z / K0 ^ 3 * K0 ^ 2 ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg K0]
    nlinarith
  have b3 : A0 * V = Cb * Lg * (V / (1 + Z)) := by rw [hA0]; ring
  have b4 : 16 * A * V ≤ 48 * Cb * (V / (1 + Z)) := by
    rw [hA]
    have h1 : 1 / (K0 ^ 2 * Real.sqrt K0) ≤ 2 / (1 + Z) := by
      calc 1 / (K0 ^ 2 * Real.sqrt K0) ≤ 1 / K0 := by
            apply one_div_le_one_div_of_le hK0pos
            have : K0 ≤ K0 ^ 2 := by nlinarith
            calc K0 ≤ K0 ^ 2 := this
              _ = K0 ^ 2 * 1 := by ring
              _ ≤ K0 ^ 2 * Real.sqrt K0 := by gcongr
        _ ≤ 2 / (1 + Z) := by
            rw [div_le_div_iff₀ hK0pos (by linarith)]; linarith
    have h2 : Z / K0 ^ 3 ≤ 1 / (1 + Z) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have e1 : Z * (1 + Z) ≤ (K0 / 2) * (2 * K0) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have e2 : K0 ^ 2 ≤ K0 ^ 3 := pow_le_pow_right₀ hK01 (by norm_num)
      calc Z * (1 + Z) ≤ (K0 / 2) * (2 * K0) := e1
        _ = K0 ^ 2 := by ring
        _ ≤ K0 ^ 3 := e2
        _ = 1 * K0 ^ 3 := by ring
    have hxy : 1 / (K0 ^ 2 * Real.sqrt K0) + Z / K0 ^ 3 ≤ 3 / (1 + Z) := by
      have e : 2 / (1 + Z) + 1 / (1 + Z) = 3 / (1 + Z) := by ring
      linarith [add_le_add h1 h2]
    calc 16 * (Cb * (1 / (K0 ^ 2 * Real.sqrt K0) + Z / K0 ^ 3)) * V
        ≤ 16 * (Cb * (3 / (1 + Z))) * V :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hxy hCb) (by norm_num)) hV
      _ = 48 * Cb * (V / (1 + Z)) := by ring
  have hVZ : 0 ≤ V / (1 + Z) := by positivity
  have hsum : A0 * K0 ^ 2 + 16 * A * K0 ^ 2 + A0 * V + 16 * A * V ≤
      64 * Cb * Lg * (1 + Z + V / (1 + Z)) := by
    have hCLg : Cb ≤ Cb * Lg := le_mul_of_one_le_right hCb hLg1
    have hX : 0 ≤ Cb * Lg := by positivity
    have hW : Cb * (V / (1 + Z)) ≤ Cb * Lg * (V / (1 + Z)) :=
      mul_le_mul_of_nonneg_right hCLg hVZ
    have p1 := mul_nonneg hX hZ.le
    have p2 := mul_nonneg hX hVZ
    have p3 := mul_nonneg hCb hVZ
    linarith
  exact mul_le_mul_of_nonneg_right hsum hLc

end Thm102S

end Goldbach1745928.V7.Spectral

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- Regular index: `λ_j ≥ 1/4`, i.e. `κ_j` real. -/
lemma kappa_regular {q : ℕ} (Dq : SpectralData q) (j : Dq.MaassIdx) (h : ¬ Dq.IsExceptional j) :
    Dq.κ j = (((Dq.κ j).re : ℝ) : ℂ) ∧ ‖Dq.κ j‖ = |(Dq.κ j).re| := by
  have him : (Dq.κ j).im = 0 := by
    rcases Dq.κ_spec j with h1 | h1
    · exact h1.1
    · exact absurd h1.2.1 h
  have e : Dq.κ j = (((Dq.κ j).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
  refine ⟨e, ?_⟩
  rw [e, Complex.norm_real, Real.norm_eq_abs]; simp

open scoped Classical in
/-- (d5a) Regular Maass spectrum against a Bessel transform at scale `Z`, from the (strong)
large sieve at one cusp. -/
theorem reg_maass_weighted {q : ℕ} (Dq : SpectralData q) (σ : SL2R) (g : ℂ → ℂ)
    {Cb Z Cε μ e M : ℝ} (hCb : 0 ≤ Cb) (hZ : 0 < Z) (hCε : 0 ≤ Cε) (hμ : 0 ≤ μ) (hM : 0 ≤ M)
    (a : ℕ → ℂ)
    (h1 : ∀ r : ℝ, ‖g r‖ ≤ Cb * (1 + |Real.log Z|) / (1 + Z))
    (h2 : ∀ r : ℝ, max (2 * Z) 1 ≤ |r| → ‖g r‖ ≤ Cb * (|r| ^ (-(5 / 2 : ℝ)) + Z / |r| ^ 3))
    (hLS : ∀ K : ℝ, 1 ≤ K → ∀ F : Finset Dq.MaassIdx,
      ∑ j ∈ F.filter (fun j => ‖Dq.κ j‖ ≤ K),
          ‖maassLin Dq j σ M a‖ ^ 2 / ‖Complex.cosh (Real.pi * Dq.κ j)‖ ≤
        Cε * (K ^ 2 + μ * M ^ (1 + e)) * l2sq M a)
    (F : Finset Dq.MaassIdx) :
    ∑ j ∈ F.filter (fun j => ¬ Dq.IsExceptional j),
        ‖maassLin Dq j σ M a‖ ^ 2 / ‖Complex.cosh (Real.pi * Dq.κ j)‖ * ‖g (Dq.κ j)‖ ≤
      64 * Cb * (1 + |Real.log Z|) * (1 + Z + μ * M ^ (1 + e) / (1 + Z)) * (Cε * l2sq M a) := by
  classical
  have hl2 : 0 ≤ l2sq M a := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine shell_combine (F.filter (fun j => ¬ Dq.IsExceptional j)) (fun j => ‖Dq.κ j‖)
    (fun j => ‖maassLin Dq j σ M a‖ ^ 2 / ‖Complex.cosh (Real.pi * Dq.κ j)‖)
    (fun j => ‖g (Dq.κ j)‖) (fun j _ => by positivity) hCb hZ (mul_nonneg hCε hl2)
    (by positivity) (fun j hj => ?_) (fun j hj hK => ?_) (fun K hK => ?_)
  · have hj' := (Finset.mem_filter.mp hj).2
    rw [(kappa_regular Dq j hj').1]; exact h1 _
  · have hj' := (Finset.mem_filter.mp hj).2
    obtain ⟨e1, e2⟩ := kappa_regular Dq j hj'
    rw [e2] at hK ⊢
    rw [e1]; exact h2 _ hK
  · refine le_trans ?_ ((hLS K hK F).trans (le_of_eq (by ring)))
    rw [Finset.filter_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
    intro j hj
    simp only [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.2⟩

end Thm102S

end Goldbach1745928.V7.Spectral
