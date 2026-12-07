import Goldbach1745928.V7.Upper.Caps
import Mathlib.MeasureTheory.Function.Floor
import Goldbach1745928.V7.Upper.Boxes

/-!
# V7 §4: the body of Proposition `prop:upper`: definitions of the split

`productBoxUpper_of_transfer` (Proof.lean) is split into
* `productBoxUpper_of_primeBoxUpper` (geometric, V7 §6 second paragraph): an
  exponent box is covered, up to `o(H_N)` tuples, by a polylogarithmic family of
  admissible original boxes (`Transfer.Box.Admissible`, Whitney-type refinement
  towards the hyperplane `∏ℓ = N`), whose total tuple mass is
  `(simplexMass + o(1)) N / log N` (PNT for the last prime, Mertens);
* `primeBoxUpper_fourMark` (sieve body at fixed `h, ρ', ε`): the exact Buchstab
  expansion `primeCount ≤ root - one + two - (threeA + threeB - four)` and the
  six one-sided transfers of `MarkedTransfer`;
* `fourMarkDensity_limit`: the combination of the six densities tends to at
  most `U_* - G₄` as `h ↓ 0`, then `ε ↓ 0`, `ρ' ↑ ρ` (identities (B), tails).
-/

open Finset MeasureTheory Set

namespace Goldbach1745928.V7.Upper

open Transfer

/-! ## The box form of the upper bound -/

/-- Tuples of a box whose complement `N - ∏ p` is prime (`Box.Admissible`
already forces `∏ p < N`). -/
noncomputable def primeCount {k : ℕ} (N : ℕ) (b : Box k) : ℝ :=
  ∑ p ∈ b.tuples, if (N - ∏ j, p j).Prime then (1 : ℝ) else 0

/-- Proposition `prop:upper` on polylogarithmic families of admissible
original boxes of rank `2 ≤ k ≤ 11`, in the normalization of
`lem:marked-transfer`. -/
def PrimeBoxUpper (c : ℝ) : Prop :=
  ∀ (κ B : ℝ) (k : ℕ), 2 ≤ k → k ≤ 11 → 0 < κ → 0 < B →
    ∀ C η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
      ∀ bs : List (Box k), (bs.length : ℝ) ≤ Real.log N ^ C →
        (∀ b ∈ bs, b.Admissible κ B N) →
        (bs.map fun b => primeCount N b).sum ≤
          (bs.map fun b => (c + η) * singularFactor N * b.card / Real.log N).sum + η * H N

theorem list_sum_map_le {α : Type*} (l : List α) {f g : α → ℝ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem box_card_nonneg {k : ℕ} (b : Box k) : 0 ≤ b.card := Nat.cast_nonneg _

theorem primeBoxUpper_mono {c c' : ℝ} (hcc : c ≤ c') (h : PrimeBoxUpper c) :
    PrimeBoxUpper c' := by
  intro κ B k hk2 hk hκ hB C η hη
  obtain ⟨N₀, hN₀⟩ := h κ B k hk2 hk hκ hB C η hη
  refine ⟨N₀, fun N hN he bs hlen hadm => (hN₀ N hN he bs hlen hadm).trans ?_⟩
  have hs : 0 ≤ singularFactor N := (universalFactor_pos.le).trans (universalFactor_le_singularFactor N)
  have hl : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  refine add_le_add_left (list_sum_map_le bs fun b _ => ?_) _
  have := box_card_nonneg b
  apply div_le_div_of_nonneg_right _ hl
  gcongr

/-- The tolerance `η` makes `PrimeBoxUpper` closed under limits of the constant. -/
theorem primeBoxUpper_of_forall_gt {c : ℝ} (h : ∀ c' > c, PrimeBoxUpper c') :
    PrimeBoxUpper c := by
  intro κ B k hk2 hk hκ hB C η hη
  obtain ⟨N₀, hN₀⟩ := h (c + η / 2) (by linarith) κ B k hk2 hk hκ hB C (η / 2) (by linarith)
  refine ⟨max N₀ 2, fun N hN he bs hlen hadm => ?_⟩
  have hb := hN₀ N ((le_max_left _ _).trans hN) he bs hlen hadm
  have hH := (H_pos ((le_max_right _ _).trans hN)).le
  have e : (bs.map fun b => (c + η / 2 + η / 2) * singularFactor N * b.card / Real.log N) =
      (bs.map fun b => (c + η) * singularFactor N * b.card / Real.log N) := by
    congr 1; funext b; ring_nf
  rw [e] at hb
  have : η / 2 * H N ≤ η * H N := by nlinarith
  linarith

/-! ## The marked terms of the four-mark expansion -/

/-- One-mark domain `h ≤ t₁ < ρ'`. -/
def oneD (h ρ' : ℝ) : Set (Fin 1 → ℝ) := {t | h ≤ t 0 ∧ t 0 < ρ'}

/-- Two-mark domain `h ≤ t₂ < t₁ < ρ'`. -/
def twoD (h ρ' : ℝ) : Set (Fin 2 → ℝ) := {t | h ≤ t 1 ∧ t 1 < t 0 ∧ t 0 < ρ'}

/-- Three-mark domain `h ≤ t₃ < t₂ < t₁ < ρ'`. -/
def threeD (h ρ' : ℝ) : Set (Fin 3 → ℝ) :=
  {t | h ≤ t 2 ∧ t 2 < t 1 ∧ t 1 < t 0 ∧ t 0 < ρ'}

/-- The three-mark cap `T₃` as a function of the vector. -/
noncomputable def T3v (t : Fin 3 → ℝ) : ℝ := T3Cap (t 0) (t 1) (t 2)

/-- Activation gap of the branch `w(t₁,t₂,t₃)` of `V`. -/
noncomputable def gapW1 (t : Fin 3 → ℝ) : ℝ :=
  min (min ((66 - 34 * t 2) / 107) (153 / 256 - 3 * t 2 / 8)) (1 - 2 * t 1) - (1 + t 0) / 2

/-- Activation gap of the branch `w(t₁,t₃,t₂)` of `V`. -/
noncomputable def gapW2 (t : Fin 3 → ℝ) : ℝ :=
  min (min ((66 - 34 * t 1) / 107) (153 / 256 - 3 * t 1 / 8)) (1 - 2 * t 2) - (1 + t 0) / 2

/-- Activation gap of the branch `ψ(v(t₁+t₃), t₁+2t₂+t₃)`. -/
noncomputable def gap13 (t : Fin 3 → ℝ) : ℝ := vCap (t 0 + t 2) - (t 0 + 2 * t 1 + t 2)

/-- Activation gap of the branch `ψ(v(t₂+t₃), 2t₁+t₂+t₃)`. -/
noncomputable def gap23 (t : Fin 3 → ℝ) : ℝ := vCap (t 1 + t 2) - (2 * t 0 + t 1 + t 2)

/-- Points at distance (in the gaps) at least `ε` from every activation wall of `T₃`. -/
def wallSlack (ε : ℝ) : Set (Fin 3 → ℝ) :=
  {t | ε ≤ |gapW1 t| ∧ ε ≤ |gapW2 t| ∧ ε ≤ |gap13 t| ∧ ε ≤ |gap23 t| ∧ ε ≤ |t 0 - μU|}

/-- The raw expansion region with slack `ε`: `P₂ + 3t₃ + ε ≤ T₃`, away from
the activation walls of `T₃`. -/
def expandRaw (ε : ℝ) : Set (Fin 3 → ℝ) :=
  {t | t 0 + t 1 + 3 * t 2 + ε ≤ T3v t} ∩ wallSlack ε

/-- The closed grid cell of mesh `ε` containing `t`. -/
def cellOf (ε : ℝ) (t : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  Set.Icc (fun i => (⌊t i / ε⌋ : ℝ) * ε) (fun i => ((⌊t i / ε⌋ : ℝ) + 1) * ε)

/-- Where the three-mark lower is expanded by a fourth mark: the union of the
grid cells of mesh `ε` inside `expandRaw ε` (so that the frontier lies in grid
hyperplanes, `T₃` is continuous, and the default fourth level has a uniform
fallback). -/
def expandSet (ε : ℝ) : Set (Fin 3 → ℝ) := {t | 0 < ε ∧ cellOf ε t ⊆ expandRaw ε}

theorem mem_cellOf {ε : ℝ} (hε : 0 < ε) (t : Fin 3 → ℝ) : t ∈ cellOf ε t := by
  constructor <;> intro i
  · have h := mul_le_mul_of_nonneg_right (Int.floor_le (t i / ε)) hε.le
    rwa [div_mul_cancel₀ _ hε.ne'] at h
  · have h := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (t i / ε)).le hε.le
    rwa [div_mul_cancel₀ _ hε.ne'] at h

theorem expandSet_sub_raw (ε : ℝ) : expandSet ε ⊆ expandRaw ε :=
  fun t ht => ht.2 (mem_cellOf ht.1 t)

theorem expandSet_subset (ε : ℝ) : expandSet ε ⊆ {t | t 0 + t 1 + 3 * t 2 + ε ≤ T3v t} :=
  (expandSet_sub_raw ε).trans Set.inter_subset_left

theorem expandRaw_anti {ε ε' : ℝ} (h : ε ≤ ε') : expandRaw ε' ⊆ expandRaw ε :=
  fun t ⟨h1, h2, h3, h4, h5, h6⟩ =>
    ⟨by simp only [Set.mem_setOf_eq] at h1 ⊢; linarith, h.trans h2, h.trans h3, h.trans h4,
      h.trans h5, h.trans h6⟩

theorem cellOf_half_subset {ε : ℝ} (hε : 0 < ε) (t : Fin 3 → ℝ) :
    cellOf (ε / 2) t ⊆ cellOf ε t := by
  intro x ⟨hx1, hx2⟩
  constructor <;> intro i
  · have h1 := hx1 i
    simp only at h1 ⊢
    have hf : (2 : ℝ) * ⌊t i / ε⌋ ≤ ⌊t i / (ε / 2)⌋ := by
      have : ((2 * ⌊t i / ε⌋ : ℤ) : ℝ) ≤ t i / (ε / 2) := by
        push_cast
        have := Int.floor_le (t i / ε)
        rw [show t i / (ε / 2) = 2 * (t i / ε) by field_simp]; linarith
      exact_mod_cast Int.le_floor.mpr this
    nlinarith
  · have h1 := hx2 i
    simp only at h1 ⊢
    have hf : (⌊t i / (ε / 2)⌋ : ℝ) + 1 ≤ 2 * ⌊t i / ε⌋ + 2 := by
      have : ⌊t i / (ε / 2)⌋ < 2 * ⌊t i / ε⌋ + 2 := by
        rw [Int.floor_lt]
        push_cast
        have := Int.lt_floor_add_one (t i / ε)
        rw [show t i / (ε / 2) = 2 * (t i / ε) by field_simp]; linarith
      have : (⌊t i / (ε / 2)⌋ : ℝ) < 2 * ⌊t i / ε⌋ + 2 := by exact_mod_cast this
      have h' : ⌊t i / (ε / 2)⌋ + 1 ≤ 2 * ⌊t i / ε⌋ + 2 := by
        have := Int.add_one_le_iff.mpr (show ⌊t i / (ε / 2)⌋ < 2 * ⌊t i / ε⌋ + 2 by exact_mod_cast this)
        omega
      exact_mod_cast h'
    nlinarith

/-- Halving the mesh enlarges the expansion region. -/
theorem expandSet_half {ε : ℝ} (hε : 0 < ε) : expandSet ε ⊆ expandSet (ε / 2) :=
  fun t ⟨_, ht⟩ => ⟨by linarith, ((cellOf_half_subset hε t).trans ht).trans
    (expandRaw_anti (by linarith))⟩

theorem measurableSet_expandSet (ε : ℝ) : MeasurableSet (expandSet ε) := by
  by_cases hε : 0 < ε
  · let φ : (Fin 3 → ℝ) → (Fin 3 → ℤ) := fun t i => ⌊t i / ε⌋
    have hφ : Measurable φ := measurable_pi_lambda _ fun i =>
      Int.measurable_floor.comp (by fun_prop : Measurable fun t : Fin 3 → ℝ => t i / ε)
    have e : expandSet ε = φ ⁻¹' {m | Set.Icc (fun i => (m i : ℝ) * ε)
        (fun i => ((m i : ℝ) + 1) * ε) ⊆ expandRaw ε} := by
      ext t; simp [expandSet, cellOf, hε, φ]
    rw [e]
    exact hφ (Set.to_countable _).measurableSet
  · have : expandSet ε = ∅ := by ext t; simp [expandSet, hε]
    rw [this]; exact MeasurableSet.empty

/-- The first three coordinates of a four-mark vector. -/
def init3 (t : Fin 4 → ℝ) : Fin 3 → ℝ := fun i => t i.castSucc

/-- Four-mark domain: `(t₁,t₂,t₃)` in the expanded part, `h ≤ t₄ < t₃`. -/
def fourD (h ρ' ε : ℝ) : Set (Fin 4 → ℝ) :=
  {t | init3 t ∈ threeD h ρ' ∩ expandSet ε ∧ h ≤ t 3 ∧ t 3 < t 2}

/-- The fourth cap: `T₄ = v(s_I)` on `C₄`, the default `T₃` elsewhere. -/
noncomputable def T4v (g : FourthMark) (t : Fin 4 → ℝ) : ℝ := by
  classical
  exact if t ∈ g.C then g.T4 t else T3v (init3 t)

/-- The combination of the six marked densities at fixed `h, ρ', ε`:
`I⁺(root, .49) - I⁻(one, v) + I⁺(two, v) - (I⁻(threeA, T₃) + I⁻(threeB, T₃) - I⁺(four, T₄))`. -/
noncomputable def fourMarkDensity (F f : ℝ → ℝ) (g : FourthMark) (h ρ' ε : ℝ) : ℝ :=
  markedDensity F (univ : Set (Fin 0 → ℝ)) (fun _ => h) (fun _ => 49 / 100) -
    markedDensity f (oneD h ρ') (fun _ => h) (fun t => vCap (t 0)) +
    markedDensity F (twoD h ρ') (fun _ => h) (fun t => vCap (t 0)) -
    (markedDensity f (threeD h ρ' \ expandSet ε) (fun t => t 2) T3v +
      markedDensity f (threeD h ρ' ∩ expandSet ε) (fun _ => h) T3v -
      markedDensity F (fourD h ρ' ε) (fun t => t 3) (T4v g))

/-- Parameter range for the sieve body (successors may shrink it; the limit
lemma provides every small `h`). -/
def Params (h ρ' ε : ℝ) : Prop :=
  0 < h ∧ h ≤ 1 / 1000 ∧ 0 < ε ∧ ε ≤ 1 / 1000 ∧ 1 / 10 ≤ ρ' ∧ ρ' < ρU


/-! ## The fourth-mark cells of `four_endpoint.py` -/

/-- One selected mesh cell of `four_endpoint.py`: corners `lo`, `hi`, the subset
`I ∋ 4` of slots and a margin `m > 0` for the strict inequalities of the cell. -/
structure FourthBox where
  lo : Fin 4 → ℝ
  hi : Fin 4 → ℝ
  I : Finset (Fin 4)
  m : ℝ

/-- The checks of `four_endpoint.py` on one cell, with margin `m`: expansion
`t₁ + t₂ + 3t₃ < T₃`, improvement `T₃ < v(s_I)`, and the complement tests. -/
def FourthBox.Valid (b : FourthBox) : Prop :=
  3 ∈ b.I ∧ 0 < b.lo 3 ∧ (∀ i, b.lo i < b.hi i) ∧
    b.hi 3 ≤ b.lo 2 ∧ b.hi 2 ≤ b.lo 1 ∧ b.hi 1 ≤ b.lo 0 ∧ b.hi 0 ≤ μU ∧ 0 < b.m ∧
    ∀ t ∈ Set.Icc b.lo b.hi, t 0 + t 1 + 3 * t 2 + b.m ≤ T3Cap (t 0) (t 1) (t 2) ∧
      T3Cap (t 0) (t 1) (t 2) + b.m ≤ vCap (∑ i ∈ b.I, t i) ∧
      ∀ j ∉ b.I, (∑ i ∈ b.I, t i) +
        (∑ i ∈ Finset.univ.filter (fun i => i < j ∧ i ∉ b.I), t i) + 2 * t j + b.m ≤
          vCap (∑ i ∈ b.I, t i)

/-- The open cell `∏ (lo i, hi i)`. -/
def FourthBox.cell (b : FourthBox) : Set (Fin 4 → ℝ) :=
  Set.univ.pi fun i => Set.Ioo (b.lo i) (b.hi i)

theorem FourthBox.cell_subset_Icc (b : FourthBox) : b.cell ⊆ Set.Icc b.lo b.hi :=
  fun _ ht => ⟨fun i => (ht i trivial).1.le, fun i => (ht i trivial).2.le⟩

theorem FourthBox.isOpen_cell (b : FourthBox) : IsOpen b.cell :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

theorem FourthBox.measurableSet_cell (b : FourthBox) : MeasurableSet b.cell :=
  b.isOpen_cell.measurableSet

/-- `C₄` is the disjoint union of the open cells (products of open intervals) of a finite list of valid
cells, and `T₄` is the cap `v(s_I)` of each cell. -/
def FourthMark.Boxed (g : FourthMark) : Prop :=
  ∃ bs : List FourthBox, (∀ b ∈ bs, b.Valid) ∧
    bs.Pairwise (fun b b' => Disjoint b.cell b'.cell) ∧
    g.C = (⋃ b ∈ bs, b.cell) ∧ ∀ b ∈ bs, ∀ t ∈ b.cell, g.T4 t = vCap (∑ i ∈ b.I, t i)

end Goldbach1745928.V7.Upper
