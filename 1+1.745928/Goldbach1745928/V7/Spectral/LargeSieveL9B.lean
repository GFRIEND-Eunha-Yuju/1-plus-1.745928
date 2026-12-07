import Goldbach1745928.V7.Spectral.LargeSieveL9A
import Goldbach1745928.V7.Spectral.LargeSieveL7Small

/-!
# L9b: the small-moduli bilinear form as a finite sum over moduli `c = qz ≤ T`
-/

noncomputable section

open Finset ComplexConjugate MeasureTheory

namespace Goldbach1745928.V7.Spectral

/-- The small-moduli bilinear form. -/
def kBilinS (q : ℕ) (σ : SL2R) (T N : ℝ) (a : ℕ → ℂ) (φ : ℝ → ℂ) : ℂ :=
  ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n * kSideS q σ T m n φ

/-- `γ ↦ ⌊γ/q⌋` is injective on the moduli. -/
lemma modIdx_inj {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hll : LowerLeftDvd q σ) :
    Function.Injective (fun γ : modulusSet q σ σ => ⌊(γ : ℝ) / q⌋₊) := by
  intro γ₁ γ₂ h
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  obtain ⟨z₁, -, h₁⟩ := modulus_eq_mul hll γ₁.2
  obtain ⟨z₂, -, h₂⟩ := modulus_eq_mul hll γ₂.2
  simp only at h
  rw [h₁, h₂, mul_div_cancel_left₀ _ hq0, mul_div_cancel_left₀ _ hq0, Nat.floor_natCast,
    Nat.floor_natCast] at h
  apply Subtype.ext
  rw [h₁, h₂, h]

lemma modIdx_eq {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hll : LowerLeftDvd q σ)
    (γ : modulusSet q σ σ) : (γ : ℝ) = ((q * ⌊(γ : ℝ) / q⌋₊ : ℕ) : ℝ) ∧ 1 ≤ ⌊(γ : ℝ) / q⌋₊ := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  obtain ⟨z, hz, h⟩ := modulus_eq_mul hll γ.2
  rw [h, mul_div_cancel_left₀ _ hq0, Nat.floor_natCast]
  exact ⟨by push_cast; ring, hz⟩

lemma finite_small {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hll : LowerLeftDvd q σ) (T : ℝ)
    (F : modulusSet q σ σ → ℂ) (hF : ∀ γ : modulusSet q σ σ, T < (γ : ℝ) → F γ = 0) :
    (Function.support F).Finite := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  refine Set.Finite.subset ((Set.finite_Iic ⌊T⌋₊).preimage
    (fun x _ y _ h => modIdx_inj hq hll h)) ?_
  intro γ hγ
  simp only [Set.mem_preimage, Set.mem_Iic]
  have hγT : (γ : ℝ) ≤ T := by
    by_contra h; push Not at h; exact hγ (hF γ h)
  have h0 : (0 : ℝ) ≤ γ := γ.2.1.le
  apply Nat.floor_le_floor
  calc (γ : ℝ) / q ≤ γ := div_le_self h0 hq1
    _ ≤ T := hγT

/-- The per-modulus bilinear sum. -/
def modSum (q : ℕ) (σ : SL2R) (N : ℝ) (a : ℕ → ℂ) (φ : ℝ → ℂ) (γ : ℝ) : ℂ :=
  ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
    (kloostermanSum q σ σ m n γ * φ (4 * Real.pi * Real.sqrt |(m : ℝ) * n| / γ))

theorem kBilinS_le {q : ℕ} {σ : SL2R} (hq : 1 ≤ q) (hll : LowerLeftDvd q σ) (T N : ℝ)
    (a : ℕ → ℂ) (φ : ℝ → ℂ) (B : ℕ → ℝ) (hB0 : ∀ c, 0 ≤ B c)
    (hB : ∀ z : ℕ, 1 ≤ z → ((q * z : ℕ) : ℝ) ≤ T → ‖modSum q σ N a φ ((q * z : ℕ) : ℝ)‖ ≤ B (q * z)) :
    ‖kBilinS q σ T N a φ‖ ≤ ∑ z ∈ Finset.Icc 1 ⌊T⌋₊, B (q * z) / (q * z : ℕ) := by
  classical
  set F : ℤ → ℤ → modulusSet q σ σ → ℂ := fun m n γ => if T < (γ : ℝ) then 0 else
    (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
      φ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ)
  have hFs : ∀ m n, Summable (F m n) := fun m n =>
    summable_of_hasFiniteSupport (finite_small hq hll T _ fun γ h => by simp [F, h])
  set G : modulusSet q σ σ → ℂ := fun γ => ∑ m ∈ dyadic N, ∑ n ∈ dyadic N,
    conj (a m) * a n * F m n γ
  have hswap : kBilinS q σ T N a φ = ∑' γ, G γ := by
    calc kBilinS q σ T N a φ = ∑ m ∈ dyadic N, ∑' γ, ∑ n ∈ dyadic N,
          conj (a m) * a n * F m n γ := by
          unfold kBilinS
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Summable.tsum_finsetSum fun (n : ℕ) _ => ((hFs (m : ℤ) (n : ℤ)).mul_left
            (conj (a m) * a n))]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [tsum_mul_left]; rfl
      _ = ∑' γ, G γ := by
          rw [Summable.tsum_finsetSum fun (m : ℕ) _ => summable_sum fun (n : ℕ) _ =>
            ((hFs (m : ℤ) (n : ℤ)).mul_left (conj (a m) * a n))]
  have hGfin : (Function.support G).Finite :=
    finite_small hq hll T _ fun γ h => by simp [G, F, h]
  have hGn : Summable (fun γ => ‖G γ‖) := (summable_of_hasFiniteSupport hGfin).norm
  set g : ℕ → ℝ := fun z => if z ∈ Finset.Icc 1 ⌊T⌋₊ then B (q * z) / (q * z : ℕ) else 0
  have hg0 : ∀ z, 0 ≤ g z := fun z => by
    simp only [g]; split_ifs
    · exact div_nonneg (hB0 _) (Nat.cast_nonneg _)
    · exact le_rfl
  have hgs : Summable g := summable_of_hasFiniteSupport ((Finset.Icc 1 ⌊T⌋₊).finite_toSet.subset
    fun z hz => by
      by_contra h
      exact hz (by simp only [g, if_neg (show z ∉ Finset.Icc 1 ⌊T⌋₊ from h)]))
  have hgsum : ∑' z, g z = ∑ z ∈ Finset.Icc 1 ⌊T⌋₊, B (q * z) / (q * z : ℕ) := by
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊T⌋₊) (fun z hz => by simp only [g, if_neg hz])]
    exact Finset.sum_congr rfl fun z hz => by simp only [g, if_pos hz]
  rw [hswap, ← hgsum]
  refine (norm_tsum_le_tsum_norm hGn).trans ?_
  refine hGn.tsum_le_tsum_of_inj (fun γ => ⌊(γ : ℝ) / q⌋₊) (modIdx_inj hq hll)
    (fun z _ => hg0 z) (fun γ => ?_) hgs
  obtain ⟨hγe, hz1⟩ := modIdx_eq hq hll γ
  set z := ⌊(γ : ℝ) / q⌋₊
  by_cases hT : T < (γ : ℝ)
  · have : G γ = 0 := by simp [G, F, hT]
    rw [this, norm_zero]; exact hg0 _
  · push Not at hT
    have hzT : z ≤ ⌊T⌋₊ := by
      apply Nat.le_floor
      have : (z : ℝ) ≤ ((q * z : ℕ) : ℝ) := by
        push_cast; exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hq)
      linarith
    have hmem : z ∈ Finset.Icc 1 ⌊T⌋₊ := Finset.mem_Icc.mpr ⟨hz1, hzT⟩
    simp only [g, if_pos hmem]
    have hγ0 : (0 : ℝ) < γ := γ.2.1
    have hGe : G γ = (((1 : ℝ) / (γ : ℝ) : ℝ) : ℂ) * modSum q σ N a φ γ := by
      simp only [G, F, if_neg (not_lt.mpr hT), modSum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
      push_cast; ring
    rw [hGe, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hγe,
      one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (hB z hz1 (hγe ▸ hT)) (Nat.cast_nonneg _)

end Goldbach1745928.V7.Spectral
