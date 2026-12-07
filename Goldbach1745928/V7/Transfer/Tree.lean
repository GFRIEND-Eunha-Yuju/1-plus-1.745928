import Goldbach1745928.V7.Transfer.Statement

/-!
# V7 §3.3–§3.10: level-1 split of `lem:marked-transfer`

The marked transfer is reduced to two independent inputs, for every fixed marked
term and tolerance, at every large even `N`:

* **sieve data** (`UpperSieveData` / `LowerSieveData`): a coefficient `ρ` on moduli
  `d ≤ Q` with the pointwise sieve inequality for the marked count of every
  `1 ≤ n ≤ N` (V7 `S_{ρ⁻} ≤ S_mark ≤ S_{ρ⁺}`, Lemmas `lem:projection`,
  `lem:box-realization`, `lem:restoration`) and the density bound
  `∑ ρ(d)/φ(d) ≤ (I⁺ + η) C(N)/log N` (resp. `≥ (I⁻ - η) C(N)/log N`);
* **distribution** (`DistributionOK`): the signed box discrepancies of `ρ`, against
  the mean `X ∑ ρ(d)/φ(d)`, sum to at most `η H_N` over every polylogarithmic family
  of admissible boxes (V7 §3.6–§3.9 and the mean replacement `X_d → X`).

`markedTransferUpper_of_data` / `markedTransferLower_of_data` assemble them.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

/-- `∑_{d ∣ n} ρ(d)`. -/
noncomputable def divSum (ρ : ℕ → ℝ) (n : ℕ) : ℝ := ∑ d ∈ n.divisors, ρ d

/-- The marked count of a single integer `n`:
`#{ℓ : ∏ℓ_i ∣ n, (n, P_N(N^{z(t)})) = 1}`. -/
noncomputable def markCount {r : ℕ} (N : ℕ) (D : Set (Fin r → ℝ))
    (z : (Fin r → ℝ) → ℝ) (n : ℕ) : ℝ :=
  ∑ ℓ ∈ markTuples N D,
    if (∏ i, ℓ i) ∣ n ∧ Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ z (expVec N ℓ)) n
    then (1 : ℝ) else 0

theorem markedSifted_eq {k r : ℕ} (N : ℕ) (b : Box k) (D : Set (Fin r → ℝ))
    (z : (Fin r → ℝ) → ℝ) :
    markedSifted N b D z = ∑ p ∈ b.tuples, markCount N D z (N - ∏ j, p j) := by
  unfold markedSifted markCount
  exact Finset.sum_comm

/-- `S_ρ(𝓑) = ∑_{p ∈ 𝓑} ∑_{d ∣ N - ∏p} ρ(d)`. -/
noncomputable def boxSieveSum {k : ℕ} (N : ℕ) (b : Box k) (ρ : ℕ → ℝ) : ℝ :=
  ∑ p ∈ b.tuples, divSum ρ (N - ∏ j, p j)

/-- The ideal density `∑_{1 ≤ d ≤ Q} ρ(d)/φ(d)`. -/
noncomputable def meanDensity (Q : ℕ) (ρ : ℕ → ℝ) : ℝ :=
  ∑ d ∈ Icc 1 Q, ρ d / (d.totient : ℝ)

/-- The distribution estimate for `ρ` at `N`: signed box discrepancies sum to at
most `η H_N` over every polylogarithmic family of admissible rank-`k` boxes. -/
def DistributionOK (κ B C η : ℝ) (k : ℕ) (N Q : ℕ) (ρ : ℕ → ℝ) : Prop :=
  ∀ bs : List (Box k), (bs.length : ℝ) ≤ Real.log N ^ C → (∀ b ∈ bs, b.Admissible κ B N) →
    (bs.map fun b => |boxSieveSum N b ρ - b.card * meanDensity Q ρ|).sum ≤ η * H N

/-- Upper sieve data for a marked term at `N`, tolerance `η`. -/
structure UpperSieveData {r : ℕ} (N : ℕ) (m : MarkedTerm r) (F : ℝ → ℝ) (η : ℝ) where
  Q : ℕ
  ρ : ℕ → ℝ
  pointwise : ∀ n, 1 ≤ n → n ≤ N → markCount N m.D m.z n ≤ divSum ρ n
  density : meanDensity Q ρ ≤
    (markedDensity F m.D m.z m.T + η) * singularFactor N / Real.log N

/-- Lower sieve data for a marked term at `N`, tolerance `η`. -/
structure LowerSieveData {r : ℕ} (N : ℕ) (m : MarkedTerm r) (f : ℝ → ℝ) (η : ℝ) where
  Q : ℕ
  ρ : ℕ → ℝ
  pointwise : ∀ n, 1 ≤ n → n ≤ N → divSum ρ n ≤ markCount N m.D m.z n
  density : (markedDensity f m.D m.z m.T - η) * singularFactor N / Real.log N ≤
    meanDensity Q ρ

theorem box_n_range {k : ℕ} {κ B : ℝ} {N : ℕ} {b : Box k} (hb : b.Admissible κ B N)
    {p : Fin k → ℕ} (hp : p ∈ b.tuples) : 1 ≤ N - ∏ j, p j ∧ N - ∏ j, p j ≤ N := by
  obtain ⟨_, _, _, _, _, hlt⟩ := hb
  have := hlt p hp
  omega

theorem Box.card_nonneg {k : ℕ} (b : Box k) : 0 ≤ b.card := Nat.cast_nonneg _

/-- One box, upper direction. -/
theorem box_upper {k r : ℕ} {κ B : ℝ} {N : ℕ} {m : MarkedTerm r} {F : ℝ → ℝ} {η : ℝ}
    (S : UpperSieveData N m F η) {b : Box k} (hb : b.Admissible κ B N) :
    markedSifted N b m.D m.z ≤
      (markedDensity F m.D m.z m.T + η) * singularFactor N * b.card / Real.log N +
        |boxSieveSum N b S.ρ - b.card * meanDensity S.Q S.ρ| := by
  have h1 : markedSifted N b m.D m.z ≤ boxSieveSum N b S.ρ := by
    rw [markedSifted_eq]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨h₁, h₂⟩ := box_n_range hb hp
    exact S.pointwise _ h₁ h₂
  have h2 := mul_le_mul_of_nonneg_left S.density b.card_nonneg
  have h3 := le_abs_self (boxSieveSum N b S.ρ - b.card * meanDensity S.Q S.ρ)
  have e : b.card * ((markedDensity F m.D m.z m.T + η) * singularFactor N / Real.log N) =
      (markedDensity F m.D m.z m.T + η) * singularFactor N * b.card / Real.log N := by ring
  linarith

/-- One box, lower direction. -/
theorem box_lower {k r : ℕ} {κ B : ℝ} {N : ℕ} {m : MarkedTerm r} {f : ℝ → ℝ} {η : ℝ}
    (S : LowerSieveData N m f η) {b : Box k} (hb : b.Admissible κ B N) :
    (markedDensity f m.D m.z m.T - η) * singularFactor N * b.card / Real.log N -
        |boxSieveSum N b S.ρ - b.card * meanDensity S.Q S.ρ| ≤
      markedSifted N b m.D m.z := by
  have h1 : boxSieveSum N b S.ρ ≤ markedSifted N b m.D m.z := by
    rw [markedSifted_eq]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨h₁, h₂⟩ := box_n_range hb hp
    exact S.pointwise _ h₁ h₂
  have h2 := mul_le_mul_of_nonneg_left S.density b.card_nonneg
  have h3 := neg_abs_le (boxSieveSum N b S.ρ - b.card * meanDensity S.Q S.ρ)
  have e : b.card * ((markedDensity f m.D m.z m.T - η) * singularFactor N / Real.log N) =
      (markedDensity f m.D m.z m.T - η) * singularFactor N * b.card / Real.log N := by ring
  linarith

theorem list_sum_le_sum {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem list_sum_map_sub {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- The level-1 inputs for the upper bound: sieve data with a distribution estimate. -/
def UpperInputs (F : ℝ → ℝ) : Prop :=
  ∀ (κ B h : ℝ) (k r : ℕ) (m : MarkedTerm r), 0 < κ → 0 < B →
    m.Regular h → m.UpperHyp k →
    ∀ C η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ S : UpperSieveData N m F η, DistributionOK κ B C η k N S.Q S.ρ

/-- The level-1 inputs for the lower bound. -/
def LowerInputs (f : ℝ → ℝ) : Prop :=
  ∀ (κ B h : ℝ) (k r : ℕ) (m : MarkedTerm r), 0 < κ → 0 < B →
    m.Regular h → m.LowerHyp k →
    ∀ C η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∃ S : LowerSieveData N m f η, DistributionOK κ B C η k N S.Q S.ρ

theorem markedTransferUpper_of_inputs {F : ℝ → ℝ} (hI : UpperInputs F) :
    MarkedTransferUpper F := by
  intro κ B h k r m hκ hB hreg hup C η hη
  obtain ⟨N₀, hN₀⟩ := hI κ B h k r m hκ hB hreg hup C η hη
  refine ⟨N₀, fun N hN hev bs hlen hadm => ?_⟩
  obtain ⟨S, hS⟩ := hN₀ N hN hev
  have hd := hS bs hlen hadm
  have := list_sum_le_sum bs _ _ fun b hb => box_upper (k := k) S (hadm b hb)
  rw [list_sum_map_add] at this
  linarith

theorem markedTransferLower_of_inputs {f : ℝ → ℝ} (hI : LowerInputs f) :
    MarkedTransferLower f := by
  intro κ B h k r m hκ hB hreg hlow C η hη
  obtain ⟨N₀, hN₀⟩ := hI κ B h k r m hκ hB hreg hlow C η hη
  refine ⟨N₀, fun N hN hev bs hlen hadm => ?_⟩
  obtain ⟨S, hS⟩ := hN₀ N hN hev
  have hd := hS bs hlen hadm
  have := list_sum_le_sum bs _ _ fun b hb => box_lower (k := k) S (hadm b hb)
  rw [list_sum_map_sub] at this
  linarith

end Goldbach1745928.V7.Transfer
