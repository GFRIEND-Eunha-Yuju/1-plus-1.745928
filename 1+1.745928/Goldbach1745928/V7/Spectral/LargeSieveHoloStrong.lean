import Goldbach1745928.V7.Spectral.LargeSieveHolo
import Goldbach1745928.V7.Spectral.LargeSieveHoloAsm

/-!
# Holomorphic part of the STRONG spectral large sieve (leaf for yuju)

The `holo` field of `SpectralLargeSieve D` (bound `Cε (K² + μN^{1+ε}) ‖a‖²`) from
`KuznetsovHyp`.  The weak form `spectralLargeSieve_holo_proved` (LargeSieveHolo.lean,
`Cε K² (1 + μN^{1+ε})`) applies Petersson to each `k ≤ K` separately and loses `K²` on the
Kloosterman term.  Suggested route (DI §§5–7, not checked): sum over `k` first.  With `k = 2l+2`,
`i^{-k}(k-1)J_{k-1}(x) = (-1)^{l+1}(2l+1)J_{2l+1}(x)`, and `∑_{l≥0} (-1)^l (2l+1) J_{2l+1}(x)
= (x/2) cos x`.  The truncated sum is therefore not bounded uniformly in `x`: for `x ≥ 1` it
needs the oscillation `e(±x)` together with `S(m,n;c)`, i.e. DI Prop 3 (`P3.p3_full`,
LargeSieveP3Pieces.lean; apply it at both cusps via `kloostermanSum_sigmaCusp_eq`).  For
`x ≤ 1`, use the existing block large sieve (`ls_sigma_bound`) and Weil (`cusp_weil`).
-/

noncomputable section

namespace Goldbach1745928.V7.Spectral

theorem spectralLargeSieve_holo_strong {D : SpectralFamily} (hK : KuznetsovHyp D) :
    ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, ∀ q σ μ, LichtmanCusp q σ μ →
    ∀ K : ℝ, 1 ≤ K → ∀ N : ℝ, 1 / 2 ≤ N → ∀ a : ℕ → ℂ,
      ∑ k ∈ (Finset.Icc 1 ⌊K⌋₊).filter Even, ∑ j : Fin ((D q).holoDim k),
          ((k - 1).factorial : ℝ) / (4 * Real.pi) ^ (k - 1) *
            ‖holoLin (D q) k j σ N a‖ ^ 2 ≤
        Cε * (K ^ 2 + μ * N ^ (1 + ε)) * l2sq N a :=
  spectralLargeSieve_holo_strong_proved hK

end Goldbach1745928.V7.Spectral
