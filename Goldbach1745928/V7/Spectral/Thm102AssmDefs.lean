import Goldbach1745928.V7.Spectral.Thm102
import Goldbach1745928.V7.Spectral.Thm102Blk
import Goldbach1745928.V7.Spectral.Thm102Levels2
import Goldbach1745928.V7.Spectral.Thm102Num
import Goldbach1745928.V7.Spectral.Thm102Num2
import Goldbach1745928.V7.Spectral.Thm102Num3

/-!
# Thm 10.2 assembly: definitions and the two numeric leaves (owner: yuju)

Context `AsCtx a C D N R S ε0 M` = the hypotheses of `LichtmanThm102` (with `ε0 ≤ 1/2`).
`X = |a|CDNRS`.  `asW = |a|MN/(C²S²R)`, `asAm = |a|MN/(C²S)`,
`asF1 n'' = (|a|n'')^θ (N/n''+RS+Am)(M+RS+Am) b̃(n'')`,
`asF2 = (CS√R)^{2θ}(N+RS)^{1-θ}(M+RS)^{1-2θ} b̃(1)` (θ = 7/32), so that
`(1/(CS))² L₁² M = M/(S(1+W)) (∑_{n''} F1 + F2)` (`asG2_eq`).
-/

noncomputable section

open Complex Finset ComplexConjugate
open scoped Classical

namespace Goldbach1745928.V7.Spectral
namespace Thm102S

def asX (a : ℤ) (C D N R S : ℝ) : ℝ := |(a : ℝ)| * C * D * N * R * S

def AsCtx (a : ℤ) (C D N R S ε0 M : ℝ) : Prop :=
  a ≠ 0 ∧ 1 ≤ C ∧ 1 ≤ D ∧ 1 ≤ N ∧ 1 ≤ R ∧ 1 / 2 ≤ S ∧ 0 < ε0 ∧ ε0 ≤ 1 / 2 ∧ 1 / 2 ≤ M ∧
    M ≤ C * S / D * asX a C D N R S ^ (2 * ε0)

def asW (a : ℤ) (C M N R S : ℝ) : ℝ := |(a : ℝ)| * M * N / (C ^ 2 * S ^ 2 * R)

def asAm (a : ℤ) (C M N S : ℝ) : ℝ := |(a : ℝ)| * M * N / (C ^ 2 * S)

def asF1 (a : ℤ) (C M N R S : ℝ) (b : ℕ → ℕ → ℕ → ℂ) (n'' : ℕ) : ℝ :=
  (|(a : ℝ)| * n'') ^ (7 / 32 : ℝ) * (N / n'' + R * S + asAm a C M N S) *
    (M + R * S + asAm a C M N S) * bTildeNormSq b N R S n''

def asF2 (C M N R S : ℝ) (b : ℕ → ℕ → ℕ → ℂ) : ℝ :=
  (C * S * Real.sqrt R) ^ (2 * (7 / 32 : ℝ)) * (N + R * S) ^ (1 - 7 / 32 : ℝ) *
    (M + R * S) ^ (1 - 2 * (7 / 32 : ℝ)) * bTildeNormSq b N R S 1

def asG2 (a : ℤ) (C M N R S : ℝ) (b : ℕ → ℕ → ℕ → ℂ) : ℝ :=
  M / (S * (1 + asW a C M N R S)) *
    (∑ n'' ∈ smoothDivisors a (2 * N), asF1 a C M N R S b n'' + asF2 C M N R S b)

/-- The exceptional split parameter `X₀(n'') = 1 + RSn''/N`. -/
def asX0 (N R S : ℝ) (n'' : ℕ) : ℝ := 1 + R * S * n'' / N

/-- The rs-sum over the coprime dyadic box. -/
def rsSum (R S : ℝ) (f : ℕ → ℕ → ℝ) : ℝ :=
  ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s), f r s

-- The leaves `asG2_eq`, `reg_rs`, `exc_rs` are proved as `asG2_eq_proved`, `reg_rs_proved`
-- (Thm102AssmReg.lean) and `exc_rs_proved` (Thm102AssmExc4.lean).

end Thm102S
end Goldbach1745928.V7.Spectral
