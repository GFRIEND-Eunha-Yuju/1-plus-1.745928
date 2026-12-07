import Goldbach1745928.V7.Transfer.Statement
import Goldbach1745928.V7.Sieve

/-!
# V7 §4: caps, the bound (U) and the gain (G4)
-/

open Finset MeasureTheory Set

namespace Goldbach1745928.V7.Upper

open Transfer

/-! ## Constants and caps of V7 §3.2 and §4 -/

noncomputable def ρU : ℝ := 19 / 96
noncomputable def μU : ℝ := 25 / 128
noncomputable def ΘU : ℝ := 299 / 500

/-- One-variable cap `v(t)` at `a_R = 1` (V7 §3.2). -/
noncomputable def vCap (t : ℝ) : ℝ :=
  min (min ((1 + t) / 2) ((32 - 34 * t) / 39)) (57 / 64 - 3 * t / 2)

/-- `ψ(A, B) = A · 1_{A ≥ B}`. -/
noncomputable def psiCap (A B : ℝ) : ℝ := if B ≤ A then A else 0

noncomputable def wCap (x y z : ℝ) : ℝ :=
  psiCap (min (min ((66 - 34 * z) / 107) (153 / 256 - 3 * z / 8)) (1 - 2 * y)) ((1 + x) / 2)

/-- The three-variable cap `V` (Lichtman (6.4)). -/
noncomputable def VCap (x y z : ℝ) : ℝ :=
  max (max (max (vCap x) (vCap y)) (max (vCap (x + y)) (vCap (x + y + z))))
    (max (max (wCap x y z) (wCap x z y))
      (max (psiCap (vCap (x + z)) (x + 2 * y + z)) (psiCap (vCap (y + z)) (2 * x + y + z))))

/-- `T₃` of V7 §4. -/
noncomputable def T3Cap (t₁ t₂ t₃ : ℝ) : ℝ := if t₁ ≤ μU then VCap t₁ t₂ t₃ else vCap t₁

/-- The ordered three-mark domain `0 < t₃ < t₂ < t₁ < ρ` (coordinates `t 0 = t₁`). -/
def threeMarkDomain : Set (Fin 3 → ℝ) := {t | 0 < t 2 ∧ t 2 < t 1 ∧ t 1 < t 0 ∧ t 0 < ρU}

/-- The analytic upper bound (U). -/
noncomputable def UStar (F f : ℝ → ℝ) : ℝ :=
  4 / ρU * F (ΘU / ρU) + 4 * ∫ t in threeMarkDomain,
    (f ((ΘU - (t 0 + t 1 + t 2)) / t 2) -
      f ((T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2)) / t 2)) / (t 0 * t 1 * t 2 ^ 2)

/-- The data of the fourth-mark improvement: the union `C₄` of the boxes of
`four_endpoint.py` and the improved fourth cap `T₄ = v(s_I)`. -/
structure FourthMark where
  C : Set (Fin 4 → ℝ)
  T4 : (Fin 4 → ℝ) → ℝ

/-- The conditions of V7 §4 on the selected fourth-mark boxes. -/
structure FourthMark.Valid (g : FourthMark) : Prop where
  measurable : MeasurableSet g.C
  ordered : ∀ t ∈ g.C, 0 < t 3 ∧ t 3 < t 2 ∧ t 2 < t 1 ∧ t 1 < t 0 ∧ t 0 ≤ μU
  expand : ∀ t ∈ g.C, t 0 + t 1 + 3 * t 2 < T3Cap (t 0) (t 1) (t 2)
  improves : ∀ t ∈ g.C, T3Cap (t 0) (t 1) (t 2) < g.T4 t
  subset_cap : ∀ t ∈ g.C, ∃ I : Finset (Fin 4), 3 ∈ I ∧ g.T4 t ≤ vCap (∑ i ∈ I, t i) ∧
    ∀ j ∉ I, (∑ i ∈ I, t i) + (∑ i ∈ Finset.univ.filter (fun i => i < j ∧ i ∉ I), t i) +
      2 * t j < g.T4 t

/-- The gain (G4). -/
noncomputable def G4Gain (F : ℝ → ℝ) (g : FourthMark) : ℝ :=
  4 * ∫ t in g.C,
    (F ((T3Cap (t 0) (t 1) (t 2) - (t 0 + t 1 + t 2 + t 3)) / t 3) -
      F ((g.T4 t - (t 0 + t 1 + t 2 + t 3)) / t 3)) / (t 0 * t 1 * t 2 * t 3 ^ 2)

end Goldbach1745928.V7.Upper
