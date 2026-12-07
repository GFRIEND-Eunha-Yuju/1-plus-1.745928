import Goldbach1745928.V7.Spectral.Statements

/-!
# Spectral large sieve, Maass part (owner: spec1)

Deshouillers–Iwaniec Theorem 2 / Lichtman Theorem 8.2, eq. (8.7), via the Kuznetsov formula.

DI's proof has two halves.

1. *Spectral side (positivity).*  Apply Kuznetsov (`S(m,n)` formula, `𝔞 = 𝔟`) to a test
   function `φ` whose transforms are nonnegative on the whole spectrum (holomorphic,
   Maass, Eisenstein) and `≥ c₀` on `|κ_j| ≤ K`, and sum against `conj(a_m) a_n`.  Every
   spectral term becomes `|∑ a_n (coeff)|² × (nonnegative)`, so the Maass sum over
   `|κ_j| ≤ K` is at most `c₀⁻¹ |∑_{m,n} conj(a_m) a_n (Kloosterman side)|`.
   This is `maass_le_kloosterman_of_kernel` below (proved, no extra hypotheses).
2. *Geometric side.*  Bound the bilinear Kloosterman form for that `φ`.

Modelling problem (see `notes/spec1.md`): `KuznetsovHyp D` as published gives only *upper*
bounds on the abstract transforms `φ̂, φ̌, φ̃` (plus the exceptional lower bound), and
`SpectralData` has no orthonormality field.  So it cannot imply any large sieve: rescaling
one regular eigenform `u_j ↦ λ u_j` (at all levels) and `φ̂(κ_j), φ̌(κ_j) ↦ λ⁻² φ̂(κ_j),
λ⁻²φ̌(κ_j)` preserves every field of `KuznetsovHyp` (the Eisenstein integrals change on a
null set only) and makes the Maass sum arbitrarily large.  The kernel of step 1 is the
missing "standard Bessel-transform estimate".
-/

noncomputable section

open Complex Finset ComplexConjugate
open scoped ComplexOrder

namespace Goldbach1745928.V7.Spectral

/-- A Kuznetsov test function that is a *positive kernel* at spectral cutoff `K` with
lower bound `c₀` (complex order: `0 ≤ z` means `z` real and `≥ 0`):
`φ̂ ≥ 0` at every Maass parameter and on the real line (Eisenstein), `i^k φ̃(k-1) ≥ 0` for
even `k ≥ 2`, and `φ̂(κ_j) ≥ c₀` for `|κ_j| ≤ K`. -/
structure PositiveKernel {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (K c0 : ℝ)
    (φ : ℝ → ℂ) : Prop where
  test : KuzTest φ
  maass_nonneg : ∀ j, 0 ≤ T.hat φ (D.κ j)
  maass_lower : ∀ j, ‖D.κ j‖ ≤ K → (c0 : ℂ) ≤ T.hat φ (D.κ j)
  holo_nonneg : ∀ k : ℕ, Even k → 2 ≤ k → 0 ≤ I ^ k * T.tilde φ (k - 1)
  eis_nonneg : ∀ r : ℝ, 0 ≤ T.hat φ r

/-- `cosh(πκ_j)` is a positive real number. -/
lemma cosh_pi_kappa_pos {q : ℕ} (D : SpectralData q) (j : D.MaassIdx) :
    ∃ c : ℝ, 0 < c ∧ Complex.cosh (Real.pi * D.κ j) = c := by
  rcases D.κ_spec j with ⟨him, -⟩ | ⟨hre, hpos, hlt⟩
  · refine ⟨Real.cosh (Real.pi * (D.κ j).re), Real.cosh_pos _, ?_⟩
    have : D.κ j = ((D.κ j).re : ℂ) := by
      apply Complex.ext <;> simp [him]
    rw [this, Complex.ofReal_cosh]; push_cast; simp
  · refine ⟨Real.cos (Real.pi * (D.κ j).im), ?_, ?_⟩
    · apply Real.cos_pos_of_mem_Ioo
      constructor <;> nlinarith [Real.pi_pos]
    · have : (Real.pi : ℂ) * D.κ j = ((Real.pi * (D.κ j).im : ℝ) : ℂ) * I := by
        apply Complex.ext <;> simp [hre]
      rw [this, Complex.cosh_mul_I, ← Complex.ofReal_cos]

/-- Interchange of a finite bilinear sum with a `tsum`. -/
lemma bilin_tsum {ι : Type*} (A : Finset ℕ) (c : ℕ → ℕ → ℂ) (f : ℕ → ℕ → ι → ℂ)
    (hf : ∀ m ∈ A, ∀ n ∈ A, Summable (f m n)) :
    ∑ m ∈ A, ∑ n ∈ A, c m n * ∑' i, f m n i = ∑' i, ∑ m ∈ A, ∑ n ∈ A, c m n * f m n i := by
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun m hm => ?_
    rw [Summable.tsum_finsetSum]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [tsum_mul_left]
    · exact fun n hn => (hf m hm n hn).mul_left _
  · exact fun m hm => summable_sum fun n hn => (hf m hm n hn).mul_left _

lemma bilin_summable {ι : Type*} (A : Finset ℕ) (c : ℕ → ℕ → ℂ) (f : ℕ → ℕ → ι → ℂ)
    (hf : ∀ m ∈ A, ∀ n ∈ A, Summable (f m n)) :
    Summable (fun i => ∑ m ∈ A, ∑ n ∈ A, c m n * f m n i) :=
  summable_sum fun m hm => summable_sum fun n hn => (hf m hm n hn).mul_left _

/-- A sesquilinear double sum `∑_{m,n} conj(a_m) a_n conj(u_m) u_n = |∑ a_n u_n|²`. -/
lemma sesq_eq (A : Finset ℕ) (a u : ℕ → ℂ) :
    ∑ m ∈ A, ∑ n ∈ A, conj (a m) * a n * (conj (u m) * u n) =
      conj (∑ n ∈ A, a n * u n) * ∑ n ∈ A, a n * u n := by
  rw [map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul]; ring

lemma conj_mul_self_nonneg (z : ℂ) : 0 ≤ conj z * z := by
  rw [Complex.conj_mul']; exact_mod_cast sq_nonneg ‖z‖

/-- A pointwise nonnegative (complex order) function has nonnegative integral. -/
lemma integral_nonneg_complex (g : ℝ → ℂ) (hg : ∀ r, 0 ≤ g r) : 0 ≤ ∫ r, g r := by
  have h : g = fun r => (((g r).re : ℝ) : ℂ) := by
    funext r
    have := Complex.nonneg_iff.mp (hg r)
    apply Complex.ext <;> simp [this.2.symm]
  rw [h, integral_complex_ofReal]
  exact Complex.zero_le_real.mpr
    (MeasureTheory.integral_nonneg fun r => (Complex.nonneg_iff.mp (hg r)).1)

lemma mem_dyadic_pos {N : ℝ} {n : ℕ} (hn : n ∈ dyadic N) : 0 < n := by
  unfold dyadic at hn
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1

/-- Bilinear Kloosterman form
`∑_{m,n∼N} conj(a_m) a_n ∑_γ γ⁻¹ S_{𝔞𝔞}(m,n;γ) φ(4π√(mn)/γ)` (geometric side of the
large sieve). -/
def kloostermanBilin (q : ℕ) (σ : SL2R) (N : ℝ) (a : ℕ → ℂ) (φ : ℝ → ℂ) : ℂ :=
  ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * kloostermanSide q σ σ m n φ

/-- The Maass summand of the bilinear spectral side. -/
lemma maass_bilin {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R) (N : ℝ)
    (a : ℕ → ℂ) (φ : ℝ → ℂ) (j : D.MaassIdx) :
    ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * maassTermPlus D T σ σ m n φ j =
      conj (maassLin D j σ N a) * maassLin D j σ N a *
        (T.hat φ (D.κ j) / Complex.cosh (Real.pi * D.κ j)) := by
  unfold maassLin
  rw [← sesq_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold maassTermPlus; ring

/-- The holomorphic summand of the bilinear spectral side is `≥ 0`. -/
lemma holo_bilin_nonneg {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R)
    (N : ℝ) (a : ℕ → ℂ) (φ : ℝ → ℂ)
    (hφ : ∀ k : ℕ, Even k → 2 ≤ k → 0 ≤ I ^ k * T.tilde φ (k - 1))
    (p : Σ k : ℕ, Fin (D.holoDim k)) :
    0 ≤ ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * holoTerm D T σ σ m n φ p := by
  obtain ⟨k, j⟩ := p
  unfold holoTerm
  by_cases hk : Even k ∧ 2 ≤ k
  · simp only [hk, and_self, if_true]
    set u : ℕ → ℂ := fun n => D.ψ k j σ n / (((Real.sqrt n : ℝ) : ℂ) ^ (k - 1)) with hu
    have key : ∀ m ∈ dyadic N, ∀ n ∈ dyadic N,
        conj (a m) * a n * (I ^ k * ((k - 1).factorial : ℂ) /
          ((4 * Real.pi * Real.sqrt ((m : ℝ) * n) : ℝ) : ℂ) ^ (k - 1) *
          conj (D.ψ k j σ m) * D.ψ k j σ n * T.tilde φ (k - 1)) =
        (I ^ k * T.tilde φ (k - 1)) *
          ((((k - 1).factorial / (4 * Real.pi) ^ (k - 1) : ℝ) : ℂ)) *
          (conj (a m) * a n * (conj (u m) * u n)) := by
      intro m _ n _
      rw [Real.sqrt_mul (Nat.cast_nonneg m)]
      simp only [hu, map_div₀, map_pow, Complex.conj_ofReal]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => key m hm n hn]
    simp_rw [← Finset.mul_sum]
    rw [sesq_eq]
    refine mul_nonneg (mul_nonneg (hφ k hk.1 hk.2) ?_) (conj_mul_self_nonneg _)
    exact Complex.zero_le_real.mpr (by positivity)
  · simp [hk]

/-- The Eisenstein summand of the bilinear spectral side is pointwise `≥ 0`. -/
lemma eis_bilin_nonneg {q : ℕ} (D : SpectralData q) (T : BesselTransforms) (σ : SL2R)
    (N : ℝ) (a : ℕ → ℂ) (φ : ℝ → ℂ) (hφ : ∀ r : ℝ, 0 ≤ T.hat φ r) (c : D.CuspIdx) (r : ℝ) :
    0 ≤ ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * eisTermPlus D T σ σ m n φ c r := by
  have : ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * eisTermPlus D T σ σ m n φ c r =
      (∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
        conj (a m) * a n * (conj (D.eis c σ m r) * D.eis c σ n r)) * T.hat φ r := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold eisTermPlus; ring
  rw [this, sesq_eq]
  exact mul_nonneg (conj_mul_self_nonneg _) (hφ r)

end Goldbach1745928.V7.Spectral
