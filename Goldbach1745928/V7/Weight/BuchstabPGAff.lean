import Goldbach1745928.V7.Weight.BuchstabPGProf
import Goldbach1745928.V7.Weight.BuchstabPairData

/-!
# Scaled integer affine functions on boxes (eunha2, pair gain)

Coordinates are `x = X / pgM`; an `AZ = (C, A, B, U)` stands for the scaled value
`C + A·X + B·Y + U·U'` (`= pgL·pgM·a(x,y,u)` for a rational affine `a`).
`mnbZ`/`mxbZ` are exact min/max over an integer box.
-/

namespace Goldbach1745928.V7.Weight

/-- Coordinate scale. -/
def pgM : ℕ := 80000
/-- Coefficient scale (`lcm` of the denominators of the `v`, `w` pieces). -/
def pgL : ℕ := 26707200

abbrev AZ := ℤ × ℤ × ℤ × ℤ

/-- Value at the doubled point `(X, Y, U) = 2·(scaled point)`, times 2. -/
def azEv (a : AZ) (X Y U : ℤ) : ℤ := 2 * a.1 + a.2.1 * X + a.2.2.1 * Y + a.2.2.2 * U
noncomputable def azR (a : AZ) (x y u : ℝ) : ℝ :=
  (a.1 : ℝ) + (a.2.1 : ℝ) * (pgM * x) + (a.2.2.1 : ℝ) * (pgM * y) + (a.2.2.2 : ℝ) * (pgM * u)
def azSub (a b : AZ) : AZ := (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)

theorem azR_sub (a b : AZ) (x y u : ℝ) : azR (azSub a b) x y u = azR a x y u - azR b x y u := by
  simp only [azR, azSub]; push_cast; ring

structure ZBox where
  x0 : ℤ
  x1 : ℤ
  y0 : ℤ
  y1 : ℤ
  u0 : ℤ
  u1 : ℤ

/-- Open cell membership (real coordinates). -/
def ZBox.In (B : ZBox) (x y u : ℝ) : Prop :=
  (B.x0 : ℝ) < pgM * x ∧ pgM * x < B.x1 ∧ (B.y0 : ℝ) < pgM * y ∧ pgM * y < B.y1 ∧
    (B.u0 : ℝ) < pgM * u ∧ pgM * u < B.u1

def mnbZ (a : AZ) (B : ZBox) : ℤ :=
  a.1 + min (a.2.1 * B.x0) (a.2.1 * B.x1) + min (a.2.2.1 * B.y0) (a.2.2.1 * B.y1) +
    min (a.2.2.2 * B.u0) (a.2.2.2 * B.u1)

def mxbZ (a : AZ) (B : ZBox) : ℤ :=
  a.1 + max (a.2.1 * B.x0) (a.2.1 * B.x1) + max (a.2.2.1 * B.y0) (a.2.2.1 * B.y1) +
    max (a.2.2.2 * B.u0) (a.2.2.2 * B.u1)

theorem min_mul_le' {c p q x : ℝ} (hp : p ≤ x) (hq : x ≤ q) : min (c * p) (c * q) ≤ c * x := by
  rcases le_total 0 c with h | h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hp h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hq h)

theorem le_max_mul' {c p q x : ℝ} (hp : p ≤ x) (hq : x ≤ q) : c * x ≤ max (c * p) (c * q) := by
  rcases le_total 0 c with h | h
  · exact (mul_le_mul_of_nonneg_left hq h).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left hp h).trans (le_max_left _ _)

theorem mnbZ_le {a : AZ} {B : ZBox} {x y u : ℝ} (h : B.In x y u) : (mnbZ a B : ℝ) ≤ azR a x y u := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [mnbZ, azR]; push_cast
  have := min_mul_le' (c := (a.2.1 : ℝ)) h1.le h2.le
  have := min_mul_le' (c := (a.2.2.1 : ℝ)) h3.le h4.le
  have := min_mul_le' (c := (a.2.2.2 : ℝ)) h5.le h6.le
  linarith

theorem le_mxbZ {a : AZ} {B : ZBox} {x y u : ℝ} (h : B.In x y u) : azR a x y u ≤ (mxbZ a B : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [mxbZ, azR]; push_cast
  have := le_max_mul' (c := (a.2.1 : ℝ)) h1.le h2.le
  have := le_max_mul' (c := (a.2.2.1 : ℝ)) h3.le h4.le
  have := le_max_mul' (c := (a.2.2.2 : ℝ)) h5.le h6.le
  linarith

/-! ## Folds -/

def lmaxZ (f : AZ → ℤ) (init : ℤ) (l : List AZ) : ℤ := l.foldl (fun m a => max m (f a)) init
def lminZ (f : AZ → ℤ) (init : ℤ) (l : List AZ) : ℤ := l.foldl (fun m a => min m (f a)) init

theorem lmaxZ_ge (f : AZ → ℤ) : ∀ (l : List AZ) (init : ℤ),
    init ≤ lmaxZ f init l ∧ ∀ a ∈ l, f a ≤ lmaxZ f init l
  | [], init => ⟨le_rfl, by simp⟩
  | b :: l, init => by
    obtain ⟨h1, h2⟩ := lmaxZ_ge f l (max init (f b))
    refine ⟨(le_max_left _ _).trans h1, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact (le_max_right _ _).trans h1
    · exact h2 a ha

theorem lminZ_le (f : AZ → ℤ) : ∀ (l : List AZ) (init : ℤ),
    lminZ f init l ≤ init ∧ ∀ a ∈ l, lminZ f init l ≤ f a
  | [], init => ⟨le_rfl, by simp⟩
  | b :: l, init => by
    obtain ⟨h1, h2⟩ := lminZ_le f l (min init (f b))
    refine ⟨h1.trans (min_le_left _ _), fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact h1.trans (min_le_right _ _)
    · exact h2 a ha

theorem lminZ_ge (f : AZ → ℤ) {v : ℤ} : ∀ (l : List AZ) (init : ℤ), v ≤ init →
    (∀ a ∈ l, v ≤ f a) → v ≤ lminZ f init l
  | [], _, h, _ => h
  | b :: l, init, h, hl =>
    lminZ_ge f l (min init (f b)) (le_min h (hl b (by simp))) fun a ha => hl a (by simp [ha])

/-- The element of `d :: l` with least value at the doubled center `(X,Y,U)`. -/
def argminZ (X Y U : ℤ) (d : AZ) (l : List AZ) : AZ :=
  l.foldl (fun b a => if azEv a X Y U < azEv b X Y U then a else b) d

theorem argminZ_mem (X Y U : ℤ) : ∀ (l : List AZ) (d : AZ), argminZ X Y U d l ∈ d :: l
  | [], d => by simp [argminZ]
  | b :: l, d => by
    have h := argminZ_mem X Y U l (if azEv b X Y U < azEv d X Y U then b else d)
    have e : argminZ X Y U d (b :: l) =
        argminZ X Y U (if azEv b X Y U < azEv d X Y U then b else d) l := rfl
    rw [e]
    rcases List.mem_cons.1 h with h | h
    · rw [h]; split_ifs <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

end Goldbach1745928.V7.Weight
