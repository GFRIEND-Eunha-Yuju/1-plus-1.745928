import Goldbach1745928.V7.Spectral.Thm102SepMain

/-!
# Spectral layer, Theorem 10.2: spectral core, elementary leaves (owner: yuju)

Plan step (d1), notes/yuju.md wave 11: the Kuznetsov-ready form `blk` is linear in the test
function, so Kuznetsov can be applied to the normalized `psiT τ Z / (1+|τ|)²` (uniform class).
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma kloostermanSide_smul (q : ℕ) (σa σb : SL2R) (m n : ℤ) (z : ℂ) (φ : ℝ → ℂ) :
    kloostermanSide q σa σb m n (fun x => z * φ x) = z * kloostermanSide q σa σb m n φ := by
  unfold kloostermanSide
  rw [← tsum_mul_left]
  congr 1; funext γ; ring

lemma blk_smul (r s : ℕ) (a' : ℤ) (M N : ℝ) (A B : ℕ → ℂ) (z : ℂ) (ψ : ℝ → ℂ) :
    blk r s a' M N A B (fun x => z * ψ x) = z * blk r s a' M N A B ψ := by
  unfold blk
  simp only [kloostermanSide_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  ring

/-- Normalized test function: `psiT τ Z = (1+|τ|)² · ψ₁` with `ψ₁` in the uniform class. -/
lemma psiT_normalized : ∃ Bχ : ℝ, 0 ≤ Bχ ∧ ∀ τ Z : ℝ, 0 < Z →
    BesselBumpClass Bχ Z (fun x => (((1 + |τ|) ^ 2)⁻¹ : ℝ) * psiT τ Z x) ∧
    KuzTest (fun x => (((1 + |τ|) ^ 2)⁻¹ : ℝ) * psiT τ Z x) ∧
    psiT τ Z = fun x => (((1 + |τ|) ^ 2 : ℝ) : ℂ) *
      ((((1 + |τ|) ^ 2)⁻¹ : ℝ) * psiT τ Z x) := by
  obtain ⟨Bχ, hB0, hB⟩ := psiT_bump
  refine ⟨Bχ, hB0, fun τ Z hZ => ?_⟩
  obtain ⟨⟨hsm, hsupp, hder⟩, ⟨hc3, hcs, hts⟩⟩ := hB τ Z hZ
  have hpos : (0 : ℝ) < (1 + |τ|) ^ 2 := by positivity
  set c : ℝ := ((1 + |τ|) ^ 2)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.mpr hpos
  have hfun : (fun x => (c : ℂ) * psiT τ Z x) = (c : ℂ) • psiT τ Z := by
    funext x; simp [smul_eq_mul]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact contDiff_const.mul hsm
  · intro x hx; apply hsupp; intro h0; apply hx; simp [h0]
  · intro k hk x
    rw [hfun, iteratedDeriv_const_smul_field, norm_smul]
    have := hder k hk x
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc0]
    calc c * ‖iteratedDeriv k (psiT τ Z) x‖ ≤ c * (Bχ * (1 + |τ|) ^ 2 * Z ^ (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_left this hc0.le
      _ = Bχ * Z ^ (-(k : ℝ)) := by rw [hc]; field_simp
  · exact contDiff_const.mul hc3
  · exact hcs.mul_left
  · exact (tsupport_mul_subset_right).trans hts
  · funext x
    rw [← mul_assoc, ← Complex.ofReal_mul, hc, mul_inv_cancel₀ hpos.ne']; simp

end Thm102S

end Goldbach1745928.V7.Spectral
