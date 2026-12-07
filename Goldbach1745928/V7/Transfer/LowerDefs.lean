import Goldbach1745928.V7.Transfer.Statement

/-!
# Shared definitions for the lower marked transfer (sowon2)

`UniformLowerLegal`, `GoodLowerPiece` (a compact inner piece of a lower marked term) and
`flTerm` (marks in `K`, constant cutoff `ξ`), used by `LowerProof.lean` and the
fundamental-lemma certificate `LowerFLProof.lean`.
-/

open MeasureTheory

namespace Goldbach1745928.V7.Transfer

/-- Lower legality, uniformly on a `ρ`-neighbourhood of `K`, for every level deficit:
marks within `ρ` of a base point `t ∈ K`, level `T t - lam`, residual cutoff `z t + ρ`. -/
def UniformLowerLegal {r : ℕ} (k : ℕ) (K : Set (Fin r → ℝ)) (z T : (Fin r → ℝ) → ℝ) : Prop :=
  ∀ lam > 0, ∃ δ₀ > 0, ∃ ρ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ t ∈ K, ∀ t', dist t' t < ρ →
    LegalLevel δ k false (T t - lam) (List.ofFn t') (z t + ρ)

/-- A compact inner piece of a lower marked term, losing at most `η` of density. -/
structure GoodLowerPiece {r : ℕ} (f : ℝ → ℝ) (m : MarkedTerm r) (k : ℕ) (η : ℝ)
    (K : Set (Fin r → ℝ)) (c : ℝ) : Prop where
  sub : K ⊆ m.D
  compact : IsCompact K
  frontier_null : volume (frontier K) = 0
  c_pos : 0 < c
  sep : ∀ t ∈ K, (2 + c) * m.z t ≤ m.T t - ∑ i, t i
  z_cont : ContinuousOn m.z K
  T_cont : ContinuousOn m.T K
  dens : markedDensity f m.D m.z m.T - η ≤ markedDensity f K m.z m.T
  legal : UniformLowerLegal k K m.z m.T

/-- The fundamental-lemma term: marks in `K`, constant cutoff `ξ`. -/
def flTerm {r : ℕ} (K : Set (Fin r → ℝ)) (ξ : ℝ) (T : (Fin r → ℝ) → ℝ) : MarkedTerm r :=
  ⟨K, fun _ => ξ, T, ∅⟩

end Goldbach1745928.V7.Transfer
