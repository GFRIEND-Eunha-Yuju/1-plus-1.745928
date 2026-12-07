import Goldbach1745928.V7.Weight.BuchstabStep
import Goldbach1745928.V7.Weight.BuchstabWalls

/-!
# The root Buchstab tree of `S₁, S₂` (V7 §5, `root.py`; member eunha2)

`S(𝒜, N^{z₀}) = S(𝒜, N^h) − Σ₁ S(𝒜_{p₁}, N^h) + Σ₂⁻ S(𝒜_{p₁p₂}, p₂)
  + Σ₂⁺ S(𝒜_{p₁p₂}, N^h) − Σ₃ S(𝒜_{p₁p₂p₃}, p₃)`,
where `Σ₂⁺` is the region `pos2 δ` on which the second lower child is expanded
(`T₂ > t₁ + 3t₂ + δ`, V7: "only when its parameter is positive").
-/

namespace Goldbach1745928.V7.Weight

open Finset MeasureTheory
open scoped Classical

/-! ## Caps `level1`, `level2`, `level3` of `root.py` (Lean indices from 0) -/

/-- `level1(x) = max(v(x), w(x,x,x))`. -/
noncomputable def level1 (x : ℝ) : ℝ := max (capV1 x) (capW x x x)

/-- `level2(x,y) = max(level1 x, v(y), v(x+y), w(x,y,y))`. -/
noncomputable def level2 (x y : ℝ) : ℝ :=
  max (max (level1 x) (capV1 y)) (max (capV1 (x + y)) (capW x y y))


/-- `level3(x,y,z) = max(level2(x,y), v(x+y+z), w(x,y,z), w(x,z,y), ψ₁₃, ψ₂₃)`; the two
`ψ` indicators are taken strict (`root.py` uses `>` for its lower enclosure). -/
noncomputable def level3 (x y z : ℝ) : ℝ :=
  max (max (level2 x y) (capV1 (x + y + z)))
    (max (max (capW x y z) (capW x z y))
      (max (psiLt (capV1 (x + z)) (x + 2 * y + z)) (psiLt (capV1 (y + z)) (2 * x + y + z))))

/-! ## Domains of the tree -/

/-- First marks `t₀ ∈ [h, z₀)`. -/
def rootD1 (h z0 : ℝ) : Set (Fin 1 → ℝ) := extendDomain rootDomain (constCut z0) h

/-- Second marks `t₁ ∈ [h, t₀)`. -/
def rootD2 (h z0 : ℝ) : Set (Fin 2 → ℝ) := extendDomain (rootD1 h z0) lastCut h

/-- Positive region of the second lower child. -/
def pos2 (δ : ℝ) : Set (Fin 2 → ℝ) := {t | t 0 + 3 * t 1 + δ < level2 (t 0) (t 1)}

/-- Third marks below the expanded second children. -/
def rootD3 (h z0 δ : ℝ) : Set (Fin 3 → ℝ) := extendDomain (rootD2 h z0 ∩ pos2 δ) lastCut h

theorem lastCut_le_of_D1 {h z0 : ℝ} : ∀ t ∈ rootD1 h z0, ∀ i, lastCut t ≤ t i := by
  intro t _ i
  rw [Subsingleton.elim i (Fin.last 0)]
  rfl

theorem lastCut_le_of_D2 {h z0 : ℝ} : ∀ t ∈ rootD2 h z0, ∀ i, lastCut t ≤ t i := by
  intro t ht i
  have h10 : t 1 < t 0 := ht.2.2
  fin_cases i
  · exact h10.le
  · exact le_rfl

/-- Exact tree decomposition. -/
theorem rootTree_eq {N : ℕ} (hN : 2 ≤ N) {h z0 : ℝ} (hz : h ≤ z0) (δ : ℝ) :
    markedNormalized 0 rootDomain (constCut z0) N =
      markedNormalized 0 rootDomain (constCut h) N
        - markedNormalized 1 (rootD1 h z0) (constCut h) N
        + markedNormalized 2 (rootD2 h z0 \ pos2 δ) lastCut N
        + markedNormalized 2 (rootD2 h z0 ∩ pos2 δ) (constCut h) N
        - markedNormalized 3 (rootD3 h z0 δ) lastCut N := by
  have e0 := markedNormalized_buchstab hN rootDomain (constCut z0) h (fun _ _ => hz)
    (fun _ _ i => i.elim0)
  have e1 := markedNormalized_buchstab hN (rootD1 h z0) lastCut h (fun t ht => ht.2.1)
    lastCut_le_of_D1
  have e2 := markedNormalized_split N 2 (rootD2 h z0) (pos2 δ) lastCut
  have e3 := markedNormalized_buchstab hN (rootD2 h z0 ∩ pos2 δ) lastCut h
    (fun t ht => ht.1.2.1) (fun t ht => lastCut_le_of_D2 t ht.1)
  rw [← rootD1] at e0
  rw [← rootD2] at e1
  rw [← rootD3] at e3
  linarith

theorem markedNormalized_nonneg {r : ℕ} (D : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ)
    {N : ℕ} (hN : 2 ≤ N) : 0 ≤ markedNormalized r D z N :=
  div_nonneg (Nat.cast_nonneg _) (H_pos hN).le

/-- Asymptotic form of the root tree: one lower for the root at `h`, one upper for the
first children, one lower for the expanded second children, one upper for the third
children; the unexpanded second children are bounded below by `0`. -/
theorem rootTree_lower {h z0 δ a b c d : ℝ} (hz : h ≤ z0)
    (h0 : AsymptoticLower (markedNormalized 0 rootDomain (constCut h)) a)
    (h1 : AsymptoticUpper (markedNormalized 1 (rootD1 h z0) (constCut h)) b)
    (h2 : AsymptoticLower (markedNormalized 2 (rootD2 h z0 ∩ pos2 δ) (constCut h)) c)
    (h3 : AsymptoticUpper (markedNormalized 3 (rootD3 h z0 δ) lastCut) d) :
    AsymptoticLower (markedNormalized 0 rootDomain (constCut z0)) (a - b + c - d) := by
  intro ε hε
  obtain ⟨n0, k0⟩ := h0 (ε / 4) (by positivity)
  obtain ⟨n1, k1⟩ := h1 (ε / 4) (by positivity)
  obtain ⟨n2, k2⟩ := h2 (ε / 4) (by positivity)
  obtain ⟨n3, k3⟩ := h3 (ε / 4) (by positivity)
  refine ⟨max (max (max n0 n1) (max n2 n3)) 2, fun N hN he => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hN
  obtain ⟨⟨⟨hn0, hn1⟩, hn2, hn3⟩, hN2⟩ := hN
  rw [rootTree_eq hN2 hz δ]
  have := markedNormalized_nonneg (rootD2 h z0 \ pos2 δ) lastCut hN2
  linarith [k0 N hn0 he, k1 N hn1 he, k2 N hn2 he, k3 N hn3 he]

/-! ## Piecewise-affine structure of the level caps -/

noncomputable def level1' {n : ℕ} (a : Aff n) : PW fun x => level1 (a.eval x) :=
  ((PW.capV1' a).max (PW.capW' a a a)).congr fun x => by simp [level1]

noncomputable def level2' {n : ℕ} (a b : Aff n) : PW fun x => level2 (a.eval x) (b.eval x) :=
  (((level1' a).max (PW.capV1' b)).max ((PW.capV1' (a.add b)).max (PW.capW' a b b))).congr
    fun x => by simp [level2]

noncomputable def level3' {n : ℕ} (a b c : Aff n) :
    PW fun x => level3 (a.eval x) (b.eval x) (c.eval x) :=
  (((level2' a b).max (PW.capV1' ((a.add b).add c))).max
    (((PW.capW' a b c).max (PW.capW' a c b)).max
      ((PW.psiLt' (PW.capV1' (a.add c)) (PW.ofAff ((a.add (b.lin 2 0)).add c))).max
        (PW.psiLt' (PW.capV1' (b.add c)) (PW.ofAff (((a.lin 2 0).add b).add c)))))).congr
    fun x => by simp only [level3, Aff.eval_add, Aff.eval_lin]; ring_nf

/-- Discharges `∀ p ∈ walls, Aff.Good p` for concrete `PW` terms. -/
macro "pw_good" : tactic => `(tactic| (
  simp only [PW.cmpWalls, PW.ofAff, PW.max, PW.min, PW.congr, PW.ite_le, PW.ite_lt, PW.psi',
    PW.psiLt', PW.capV1', PW.capW', level1', level2', level3', List.product, List.flatMap,
    List.map, List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append,
    List.cons_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  and_intros
  all_goals first
    | (refine ⟨0, ?_⟩; simp [Aff.lin, Aff.coord, Aff.add, Aff.const] <;> norm_num; done)
    | (refine ⟨1, ?_⟩; simp [Aff.lin, Aff.coord, Aff.add, Aff.const] <;> norm_num; done)
    | (refine ⟨2, ?_⟩; simp [Aff.lin, Aff.coord, Aff.add, Aff.const] <;> norm_num; done)))

/-- `CapLegal` is closed under `max`. -/
theorem capLegal_max {r : ℕ} {t : Fin r → ℝ} {z A B : ℝ} (hA : CapLegal t z A)
    (hB : CapLegal t z B) : CapLegal t z (max A B) := by
  rcases max_choice A B with h | h <;> rw [h] <;> assumption

/-- A component above `1/2` with a factorization rule, or at most `1/2` (BV). -/
theorem capLegal_of {r : ℕ} {t : Fin r → ℝ} {z A : ℝ} (hA : A < 3 / 5)
    (hsq : ∀ T, 1 / 2 < T → MarkSquares t T)
    (hrule : 1 / 2 < A → SubsetRule t A ∨ ThreeVarRule t z A) : CapLegal t z A := by
  by_cases h : A ≤ 1 / 2
  · exact Or.inl h
  · have h' : 1 / 2 < A := not_le.mp h
    exact Or.inr ⟨hA, hsq A h', hrule h'⟩

end Goldbach1745928.V7.Weight
