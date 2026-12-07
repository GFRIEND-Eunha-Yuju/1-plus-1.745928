import Goldbach1745928.V7.Spectral.Geometry
import Goldbach1745928.V7.Spectral.Kloosterman
import Goldbach1745928.V7.Spectral.Completion
import Goldbach1745928.V7.Spectral.LargeSieveMain
import Goldbach1745928.V7.Spectral.LargeSieveEis
import Goldbach1745928.V7.Spectral.LargeSieveHolo
import Goldbach1745928.V7.Spectral.LargeSieveHoloAsm
import Goldbach1745928.V7.Spectral.LargeSieveStrong
import Goldbach1745928.V7.Spectral.Exceptional
import Goldbach1745928.V7.Spectral.Thm102AssmMain

/-!
# Spectral layer: proof skeleton for `LichtmanThm18Q1` (owner: yuju)

Decomposition of Lichtman §§8–10 (arXiv:2309.08522v1).  All statements use the abstract
spectral data `D` of `Statements.lean`.  Spectral sums are stated over arbitrary finite
subfamilies `F` of the basis (equivalent to `tsum` bounds for nonnegative terms, and
avoiding summability side conditions).

Open `sorry`s are listed in `notes/yuju.md`.
-/

noncomputable section

open Complex Finset ComplexConjugate
open scoped Classical

namespace Goldbach1745928.V7.Spectral

/-- Exceptional parameter `t_j = Im κ_j` (`0` on the regular spectrum). -/
def SpectralData.t {q : ℕ} (D : SpectralData q) (j : D.MaassIdx) : ℝ := (D.κ j).im

/-! ## §8: spectral large sieve (DI Theorem 2 = Lichtman Theorem 8.2) -/

/-- Lichtman Theorem 8.2, Maass part, for the cusps of `LichtmanCusp`, in the weak form
`∑_{|κ_j| ≤ K} |∑_{n∼N} a_n ρ_{j𝔞}(n)|² / cosh(πκ_j) ≪_ε K² (1 + μ(𝔞) N^{1+ε}) ‖a_N‖²`
(DI have `K² + μN^{1+ε}`; the extra `K²` on the second term costs only `log X` in Lichtman's
dyadic `K`-sums).  Needs Kim–Sarnak (`Im κ_j ≤ 7/64`) for the kernel lower bound.
Proved by spec1 (LargeSieveMain.lean). -/
theorem spectralLargeSieve_maass {D : SpectralFamily} (hK : KuznetsovHyp D)
    (hKS : KimSarnakHyp D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => ‖(D q).κ j‖ ≤ K),
            ‖maassLin (D q) j σ N a‖ ^ 2 / ‖Complex.cosh (Real.pi * (D q).κ j)‖ ≤
          Cε * K ^ 2 * (1 + μ * N ^ (1 + ε)) * l2sq N a :=
  spectralLargeSieve_maass_proved hK hKS

/-- **Deshouillers–Iwaniec Theorem 2, strong form** (all three parts, `K² + μN^{1+ε}`), at the
cusps of `LichtmanCusp`.  This is the only input of `lichtmanThm102_of_LS` not yet proved
(owner: spec1, Spectral/LargeSieve*.lean; route in notes/spec1.md sessions 9–12, DI Prop. 3).
The weak form `K²(1 + μN^{1+ε})` proved in `spectralLargeSieve_maass` does not suffice for
Theorem 10.2 (notes/yuju.md, wave 11 BLOCKER). -/
theorem spectralLargeSieve_strong {D : SpectralFamily} (hK : KuznetsovHyp D)
    (hKS : KimSarnakHyp D) : SpectralLargeSieve D :=
  ⟨spectralLargeSieve_maass_strong hK hKS, spectralLargeSieve_holo_strong_proved hK,
    spectralLargeSieve_eis_strong hK⟩

/-! ## §9.1: exceptional spectrum, fixed level (Lichtman Theorem 9.1 = DI Theorem 5) -/

/-- Lichtman Theorem 9.1 with `θ_q ≤ θ = 7/32`:
`∑_{λ_j<1/4} X^{2t_j} |∑_{n∼N} a_n ρ_{j𝔞}(n)|² ≪_ε
  (1 + log q)(1 + (μNX)^θ)(1 + (μN^{1+ε})^{1-θ}) ‖a_N‖²`.
The factor `1 + log q` (wave 8, spec2 request) is spec2's math issue 1: for `|κ| < 1` only
(8.8) is available, so Lichtman's bound without it is not derivable from `BesselBounds`; it is
harmless for Theorem 10.2, which has a factor `(CMNRS)^ε`. -/
theorem exceptional_fixedLevel {D : SpectralFamily} (hK : KuznetsovHyp D)
    (hKS : KimSarnakHyp D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
      ∀ N X : ℝ, 1 ≤ N → 1 ≤ X → ∀ a : ℕ → ℂ, ∀ F : Finset (D q).MaassIdx,
        ∑ j ∈ F.filter (fun j => (D q).IsExceptional j),
            X ^ (2 * (D q).t j) * ‖maassLin (D q) j σ N a‖ ^ 2 ≤
          Cε * (1 + Real.log q) * (1 + (μ * N * X) ^ (7 / 32 : ℝ)) *
            (1 + (μ * N ^ (1 + ε)) ^ (1 - 7 / 32 : ℝ)) * l2sq N a := by
  exact exceptional_fixedLevel_of_weak hK hKS (spectralLargeSieve_maass hK hKS)
    (spectralLargeSieve_eis_proved hK) (holoLS_of_weak (spectralLargeSieve_holo_proved hK))

/-! ## §9.2: exceptional spectrum on average over the level -/

-- Lichtman Theorem 9.3 (`exceptional_average`) was removed in wave 8: it is used only for
-- Theorem 10.1, which V7 does not consume (spec2 analysis).

-- Lichtman Theorem 9.4 (`kloosterman_sum_sum`) is proved in `Kloosterman.lean`.

/-- Lichtman Theorem 9.5 (DI Theorem 7), `θ = 7/32`, `a_n = 1_{N < n ≤ N₁}`, `N₁ ≤ 2N`:
`∑_q ∑_{λ_j<1/4} X^{4t_j} |∑_{N<n≤N₁} ρ_{j∞}(n)|² ≪_ε
  (QN)^ε (1 + (NX²/(Q+N)²)^θ)(Q+N)N`. -/
theorem exceptional_average_interval {D : SpectralFamily} (hK : KuznetsovHyp D)
    (hKS : KimSarnakHyp D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ Q X N : ℝ, 1 ≤ Q → 1 ≤ X → 1 ≤ N →
      ∀ N₁ : ℝ, N < N₁ → N₁ ≤ 2 * N → ∀ F : (q : ℕ) → Finset (D q).MaassIdx,
        ∑ q ∈ Finset.Ioc ⌊Q⌋₊ ⌊16 * Q⌋₊, ∑ j ∈ (F q).filter (fun j => (D q).IsExceptional j),
            X ^ (4 * (D q).t j) *
              ‖∑ n ∈ Finset.Ioc ⌊N⌋₊ ⌊N₁⌋₊, (D q).ρ j 1 n‖ ^ 2 ≤
          Cε * (Q * N) ^ ε * (1 + (N * X ^ 2 / (Q + N) ^ 2) ^ (7 / 32 : ℝ)) *
            (Q + N) * N := by
  exact exceptional_average_interval_of_weak hK hKS (spectralLargeSieve_maass hK hKS)
    (spectralLargeSieve_eis_proved hK) (holoLS_of_weak (spectralLargeSieve_holo_proved hK))

/-! ## §10: quintilinear forms (Lichtman Theorem 10.2, `q₀ = 1`, `t = 0`) -/

-- `LichtmanThm102` (dual form) is stated in `Thm102.lean`.

/-- Lichtman Theorem 10.2 from the spectral hypotheses: Kuznetsov for `(∞, 1/s)` on
`Γ₀(rs)`, ABL factorization, large sieve for the regular spectrum, Theorems 9.1 and 9.5
for the exceptional spectrum.  (Lichtman proves it only for weights of the special form
`g = (CS√R/(cs√r)) f(4π√(amn)/(cs√r))`; the general weight needs separation of variables,
not written in the paper.) -/
theorem lichtmanThm102_of_hyp {D : SpectralFamily} (hK : KuznetsovHyp D)
    (hKS : KimSarnakHyp D) (hABL : ABLFactorizationHyp D) : LichtmanThm102 :=
  lichtmanThm102_of_LS hK hKS hABL (spectralLargeSieve_strong hK hKS)

/-- Theorem 1.8 (`q₀ = 1`) from Theorem 10.2 by completion of sums (Poisson summation in
`d`).  Lichtman gives no proof ("standard completion of sums argument", citing DI
Theorem 12 and Drappeau Theorem 2.1).  This step is elementary but long. -/
theorem lichtmanThm18Q1_of_thm102 (h : LichtmanThm102) : LichtmanThm18Q1 :=
  lichtmanThm18Q1_of_thm102_proved h

/-- **Main theorem of the spectral layer** (`q₀ = 1` form). -/
theorem lichtmanThm18Q1_of_hyp {D : SpectralFamily} (hK : KuznetsovHyp D)
    (hKS : KimSarnakHyp D) (hABL : ABLFactorizationHyp D) : LichtmanThm18Q1 :=
  lichtmanThm18Q1_of_thm102 (lichtmanThm102_of_hyp hK hKS hABL)

end Goldbach1745928.V7.Spectral
