import Goldbach1745928.V7.Transfer.LargeCoreDefs
import Goldbach1745928.V7.Transfer.LargeExc
import Goldbach1745928.V7.Transfer.LargeBasic
import Goldbach1745928.V7.Lichtman.SmoothModuliRecip
import Goldbach1745928.LongVariableDistribution

/-!
# V7 `lem:no-medium-slot`: definitions

* `lamT z E e`: Möbius truncated to squarefree `z`-smooth `e ≤ E`;
  `rtil z E n = ∑_{e ∣ n} lamT z E e` is the truncated roughness expansion
  (equal to `1_{P⁻(n) > z}` unless the `z`-smooth part of `n` exceeds `E`).
* `roughInd z n = 1_{P⁻(n) > z}`.
* `engF`: a finite linear combination of two-variable rectangles
  `∑_σ α σ ∑_{x ∈ [A₁,B₁), y ∈ [A₂,B₂)} 1_{v σ · x · y = n} w₁(x)ρ(x) w₂(y)ρ(y)`.
* `excSet N`: the `n < N` whose `z₀(N)`-smooth part exceeds `N^{1/log log N}`.
-/

open Finset
open scoped Classical ArithmeticFunction.Moebius

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction

/-- Möbius truncated to squarefree `z`-smooth `e ≤ E`. -/
noncomputable def lamT (z E : ℝ) (e : ℕ) : ℝ :=
  if Squarefree e ∧ (∀ p : ℕ, p.Prime → p ∣ e → (p : ℝ) ≤ z) ∧ (e : ℝ) ≤ E then (μ e : ℝ) else 0

/-- The truncated roughness expansion. -/
noncomputable def rtil (z E : ℝ) (n : ℕ) : ℝ := ∑ e ∈ n.divisors, lamT z E e

/-- The roughness indicator. -/
noncomputable def roughInd (z : ℝ) (n : ℕ) : ℝ := if HeathBrown.Rough z n then 1 else 0

/-- The smoothness threshold `y₀ = N^{1/log log N}`. -/
noncomputable def yNM (N : ℕ) : ℝ := (N : ℝ) ^ (1 / Real.log (Real.log N))

/-- The exceptional set of large smooth part. -/
noncomputable def excSet (N : ℕ) : Finset ℕ :=
  (range N).filter fun n => yNM N < (Lichtman.smoothPart n (Lichtman.z0 N) : ℝ)

/-- A finite linear combination of rectangle weights. -/
noncomputable def engF {ι : Type*} (I : Finset ι) (v : ι → ℕ) (α : ι → ℝ)
    (A₁ B₁ A₂ B₂ : ι → ℕ) (w₁ w₂ ρ : ℕ → ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ∑ σ ∈ I, α σ * ∑ x ∈ Ico (A₁ σ) (B₁ σ),
      ∑ y ∈ Ico (A₂ σ) (B₂ σ), if v σ * x * y = n then w₁ x * ρ x * (w₂ y * ρ y) else 0,
    by simp⟩

theorem engF_apply {ι : Type*} (I : Finset ι) (v : ι → ℕ) (α : ι → ℝ)
    (A₁ B₁ A₂ B₂ : ι → ℕ) (w₁ w₂ ρ : ℕ → ℝ) (n : ℕ) :
    engF I v α A₁ B₁ A₂ B₂ w₁ w₂ ρ n = if n = 0 then 0 else ∑ σ ∈ I, α σ *
      ∑ x ∈ Ico (A₁ σ) (B₁ σ), ∑ y ∈ Ico (A₂ σ) (B₂ σ),
        if v σ * x * y = n then w₁ x * ρ x * (w₂ y * ρ y) else 0 := rfl

end Goldbach1745928.V7.Transfer
