import Goldbach1745928.V7.Spectral.LargeSieveHoloK2
import Goldbach1745928.V7.Spectral.LargeSieveHoloK3b

/-!
# Holomorphic strong large sieve, medium moduli M1: block bounds (owner: yuju2)

`hB C f`: the block functional over a finite set `C ⊆ ℝ` of moduli. For a dyadic block
`C ⊆ [G/2, G]` and `0 ≤ θ ≤ 1`:
`‖hB C (sin(xθ))‖ ≤ expMaj q N 1 G ‖a‖²` (`expBlock1`) and
`‖hB C (x cos(xθ))‖ ≤ (16πN/G) expMaj q N 1 G ‖a‖²` (`expBlockX`).
-/

noncomputable section

open Complex Finset ComplexConjugate

namespace Goldbach1745928.V7.Spectral

namespace HM

/-- The block functional over a finite set of real moduli. -/
def hB (q : ℕ) (σ : SL2R) (N : ℝ) (a : ℕ → ℂ) (C : Finset ℝ) (f : ℝ → ℂ) : ℂ :=
  ∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
    ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
      f (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ))

variable {q : ℕ} {σ : SL2R} {N : ℝ} {a : ℕ → ℂ} {C : Finset ℝ}

lemma hB_add (f g : ℝ → ℂ) :
    hB q σ N a C (fun x => f x + g x) = hB q σ N a C f + hB q σ N a C g := by
  unfold hB; simp only [mul_add, Finset.sum_add_distrib]

lemma hB_smul (c : ℂ) (f : ℝ → ℂ) :
    hB q σ N a C (fun x => c * f x) = c * hB q σ N a C f := by
  unfold hB; simp only [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma hB_expW (s θ : ℝ) :
    hB q σ N a C (fun x => Complex.exp (I * ((s * (x * θ) : ℝ) : ℂ))) =
      ∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ * expW s θ m n γ) := by
  unfold hB expW; push_cast; rfl

lemma hB_xexpW (s θ : ℝ) :
    hB q σ N a C (fun x => ((x : ℝ) : ℂ) * Complex.exp (I * ((s * (x * θ) : ℝ) : ℂ))) =
      ∑ γ ∈ C, ∑ m ∈ dyadic N, ∑ n ∈ dyadic N, conj (a m) * a n *
        ((((1 : ℝ) / γ : ℝ) : ℂ) * kloostermanSum q σ σ m n γ *
          (((4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / γ) : ℝ) : ℂ) * expW s θ m n γ) := by
  unfold hB expW; push_cast
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma sin_eq (t : ℝ) : ((Real.sin t : ℝ) : ℂ) =
    (-(I / 2)) * Complex.exp (I * ((1 * t : ℝ) : ℂ)) +
      (I / 2) * Complex.exp (I * (((-1) * t : ℝ) : ℂ)) := by
  rw [Complex.ofReal_sin, Complex.sin]
  push_cast
  ring_nf

lemma cos_eq (t : ℝ) : ((Real.cos t : ℝ) : ℂ) =
    (1 / 2) * Complex.exp (I * ((1 * t : ℝ) : ℂ)) +
      (1 / 2) * Complex.exp (I * (((-1) * t : ℝ) : ℂ)) := by
  rw [Complex.ofReal_cos, Complex.cos]
  push_cast
  ring_nf

lemma expMaj_mono (q : ℕ) {N θ G : ℝ} (hN : 0 ≤ N) (hG : 0 < G) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    expMaj q N θ G ≤ expMaj q N 1 G := by
  have hl : 0 ≤ lsLam q G := by unfold lsLam; positivity
  have hpi := Real.pi_pos
  unfold expMaj
  have h1 : 16 * Real.pi * θ * N / G ≤ 16 * Real.pi * 1 * N / G := by gcongr
  have h0 : 0 ≤ 16 * Real.pi * θ * N / G := by positivity
  gcongr

lemma l2sq_sqrt_le (N : ℝ) (hN : 0 ≤ N) (a : ℕ → ℂ) :
    l2sq N (fun n => a n * ((Real.sqrt n : ℝ) : ℂ)) ≤ 2 * N * l2sq N a := by
  unfold l2sq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn2 : (n : ℝ) ≤ 2 * N := by
    have := (Finset.mem_Ioc.mp hn).2
    have h : (n : ℝ) ≤ (⌊2 * N⌋₊ : ℝ) := by exact_mod_cast this
    linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ 2 * N)]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  have := sq_nonneg ‖a n‖
  nlinarith

section blocks
variable (hq : 1 ≤ q) (hσ : IsScalingMatrix q σ) (hll : LowerLeftDvd q σ) (hdi : DiagInt q σ)
  {G : ℝ} (hG : 0 < G) (hC : ∀ γ ∈ C, G / 2 ≤ γ ∧ γ ≤ G) (hN : 1 / 2 ≤ N)

include hq hσ hll hdi hG hC hN in
lemma block_sin {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖hB q σ N a C (fun x => ((Real.sin (x * θ) : ℝ) : ℂ))‖ ≤ expMaj q N 1 G * l2sq N a := by
  have e : (fun x : ℝ => ((Real.sin (x * θ) : ℝ) : ℂ)) = fun x =>
      (-(I / 2)) * Complex.exp (I * ((1 * (x * θ) : ℝ) : ℂ)) +
        (I / 2) * Complex.exp (I * (((-1) * (x * θ) : ℝ) : ℂ)) := by
    ext x; exact sin_eq _
  rw [e, hB_add, hB_smul, hB_smul, hB_expW, hB_expW]
  have h1 := expBlock1 hq hσ hll hdi C hG hC N θ 1 hN hθ (by norm_num) a
  have h2 := expBlock1 hq hσ hll hdi C hG hC N θ (-1) hN hθ (by norm_num) a
  have hm := expMaj_mono q (by linarith : (0 : ℝ) ≤ N) hG hθ hθ1
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  have hI : ‖I / 2‖ = 1 / 2 := by simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, hI]
  have := mul_le_mul_of_nonneg_right hm hl
  linarith

include hq hσ hll hdi hG hC hN in
lemma block_xcos {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ‖hB q σ N a C (fun x => ((x * Real.cos (x * θ) : ℝ) : ℂ))‖ ≤
      16 * Real.pi * N / G * expMaj q N 1 G * l2sq N a := by
  have e : (fun x : ℝ => ((x * Real.cos (x * θ) : ℝ) : ℂ)) = fun x =>
      (1 / 2) * (((x : ℝ) : ℂ) * Complex.exp (I * ((1 * (x * θ) : ℝ) : ℂ))) +
        (1 / 2) * (((x : ℝ) : ℂ) * Complex.exp (I * (((-1) * (x * θ) : ℝ) : ℂ))) := by
    ext x; rw [Complex.ofReal_mul, cos_eq]; ring
  rw [e, hB_add, hB_smul, hB_smul, hB_xexpW, hB_xexpW]
  have h1 := expBlockX hq hσ hll hdi C hG hC N θ 1 hN hθ (by norm_num) a
  have h2 := expBlockX hq hσ hll hdi C hG hC N θ (-1) hN hθ (by norm_num) a
  have hm := expMaj_mono q (by linarith : (0 : ℝ) ≤ N) hG hθ hθ1
  have hl : 0 ≤ l2sq N a := Finset.sum_nonneg fun n _ => by positivity
  have hs := l2sq_sqrt_le N (by linarith) a
  have hM0 : 0 ≤ expMaj q N θ G := by
    have : 0 ≤ lsLam q G := by unfold lsLam; positivity
    unfold expMaj; have : 0 ≤ N := by linarith
    positivity
  have hpi := Real.pi_pos
  have h3 : 8 * Real.pi / G * expMaj q N θ G *
      l2sq N (fun n => a n * ((Real.sqrt n : ℝ) : ℂ)) ≤
      8 * Real.pi / G * expMaj q N 1 G * (2 * N * l2sq N a) := by
    have : 0 ≤ l2sq N (fun n => a n * ((Real.sqrt n : ℝ) : ℂ)) :=
      Finset.sum_nonneg fun n _ => by positivity
    have : 0 ≤ expMaj q N 1 G := hM0.trans hm
    gcongr
  have hh : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hh]
  have e2 : 16 * Real.pi * N / G * expMaj q N 1 G * l2sq N a =
      8 * Real.pi / G * expMaj q N 1 G * (2 * N * l2sq N a) := by ring
  rw [e2]
  linarith

end blocks

end HM

end Goldbach1745928.V7.Spectral
