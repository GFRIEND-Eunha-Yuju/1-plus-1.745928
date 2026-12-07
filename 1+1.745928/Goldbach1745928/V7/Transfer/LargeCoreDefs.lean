import Goldbach1745928.V7.Transfer.LargePP
import Goldbach1745928.V7.Transfer.LargeRoughSW
import Goldbach1745928.V7.Transfer.DistSmallSum

/-!
# V7 §3.7: Heath-Brown factors

A *factor* `(s, r)` is a slot kind `s ∈ {1, μ, log}` and a dyadic index `r`
(`n ∈ dy r`, i.e. `2^r/2 < n ≤ 2^r`); `facAF z Y (s, r)` is the coefficient
`raw_s(n)` on `z`-rough `n ∈ dy r`, with the Möbius cutoff `n ≤ Y` for `s = μ`.
A factor is *medium* if `N^{3δ} ≤ 2^r/2` and `2^r ≤ N^{1/3+δ/4}` (V7 `lem:rough-sw` range).
-/

open Finset
open scoped Classical ArithmeticFunction.Moebius

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction

/-- The raw coefficient of a slot kind. -/
noncomputable def SlotKind.raw : SlotKind → ℕ → ℝ
  | .one => fun _ => 1
  | .mob => fun n => (μ n : ℝ)
  | .log => fun n => Real.log n

/-- A Heath-Brown factor restricted to a dyadic range. -/
noncomputable def facAF (z : ℝ) (Y : ℕ) (f : SlotKind × ℕ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ dy f.2 ∧ HeathBrown.Rough z n ∧ (f.1 = SlotKind.mob → n ≤ Y) then
      f.1.raw n else 0, by
    have : (0 : ℕ) ∉ dy f.2 := by rw [dy_eq]; simp
    simp [this]⟩

theorem facAF_apply (z : ℝ) (Y : ℕ) (f : SlotKind × ℕ) (n : ℕ) :
    facAF z Y f n = if n ∈ dy f.2 ∧ HeathBrown.Rough z n ∧ (f.1 = SlotKind.mob → n ≤ Y) then
      f.1.raw n else 0 := rfl

/-- The Dirichlet product of a list of factors. -/
noncomputable def prodFac (z : ℝ) (Y : ℕ) (l : List (SlotKind × ℕ)) : ArithmeticFunction ℝ :=
  (l.map (facAF z Y)).prod

/-- A medium factor. -/
def IsMed (N : ℕ) (δ : ℝ) (f : SlotKind × ℕ) : Prop :=
  (N : ℝ) ^ (3 * δ) ≤ (2 : ℝ) ^ f.2 / 2 ∧ (2 : ℝ) ^ f.2 ≤ (N : ℝ) ^ (1 / 3 + δ / 4)

/-- The kinds of the `j`-th Heath-Brown term (`j = 1, 2, 3`). -/
def hbKinds : ℕ → List SlotKind
  | 1 => [.mob, .log]
  | 2 => [.mob, .mob, .one, .log]
  | _ => [.mob, .mob, .mob, .one, .one, .log]

/-- The coefficient `(-1)^{j-1} C(3,j)` of the `j`-th Heath-Brown term. -/
def hbCoef : ℕ → ℝ
  | 1 => 3
  | 2 => -3
  | _ => 1

/-- The factor list of the `j`-th term with dyadic indices `r`. -/
def hbList (j : ℕ) (r : Fin (hbKinds j).length → ℕ) : List (SlotKind × ℕ) :=
  List.ofFn fun v => ((hbKinds j).get v, r v)

/-- The Heath-Brown cutoff for a slot `[lo, t)` with `t ≤ 2lo + 1`. -/
noncomputable def hbY (lo : ℕ) : ℕ := ⌊((2 * lo + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)⌋₊

end Goldbach1745928.V7.Transfer
