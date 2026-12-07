import Goldbach1745928.V7.Transfer.Statement
import Goldbach1745928.ThreeVariableCap

/-!
# V7 §3.2: Lichtman Proposition 6.1 / Lemma 6.3 in the `LegalLevel` interface

Lichtman Lemma 6.3 (critical-interval factorization with greedy two-bin
allocation) is `ModulusFactorization.selected_factorization` in the existing
library.  Here it is transported to the published predicate `LegalLevel`:
the selected-subset branch of V7 §3.2 (`T < v(s_I)` with complement square
tests) and its special case `I = {1}` (Lichtman Proposition 6.1, one-variable
cap `ϑ(t₁)`).  The physical level `L` plays the role of `ϑ - 2δ` in Lichtman,
so the cap hypothesis reads `L + 2δ ≤ ϑ_{1+δ}(s_I)`.
-/

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.ModulusFactorization

theorem residual_squareTests {upper : Bool} {cap : ℝ} {e : List ℝ}
    (hdec : e.Pairwise (· > ·)) (hpos : ∀ y ∈ e, 0 < y)
    (hsupp : ResidualSupport upper cap e) : SquareTests id cap e := by
  have hdec' : e.Pairwise (fun x y => id y ≤ id x) := hdec.imp fun h => le_of_lt h
  have hnn : ∀ x ∈ e, 0 ≤ id x := fun x hx => (hpos x hx).le
  cases upper with
  | true =>
    exact squareTests_of_cubeTests id e cap true hdec' hnn
      (by simpa [ResidualSupport] using hsupp) (fun _ _ _ h => absurd h (by decide))
  | false =>
    simp only [ResidualSupport] at hsupp
    exact squareTests_of_cubeTests id e cap false hdec' hnn hsupp.1
      (fun x tl hx _ => hsupp.2 x tl hx)

/-- V7 §3.2 selected-subset branch (Lichtman Lemma 6.3 with greedy two-bin
allocation of the complement): a level `L` is legal for the marks `t` when the
selected marks `chosen` have sum in the critical interval at `L + 2δ`, the
full mark square tests hold at `L`, and the complement marks satisfy their
square tests after removing `chosen`.  Valid for both directions, every rank
and every residual cutoff. -/
theorem legalLevel_of_selected {δ L z : ℝ} {k : ℕ} {upper : Bool}
    {t chosen restM : List ℝ}
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100000) (hL : L + 2 * δ ≤ 3 / 5) (hL3 : 1 / 3 ≤ L)
    (hperm : t.Perm (chosen ++ restM))
    (hcrit : CriticalInterval (1 + δ) (L + 2 * δ) chosen.sum)
    (hsq : SquareTests id L t)
    (hcomp : SquareTests id (L - chosen.sum) restM) :
    LegalLevel δ k upper L t z := by
  refine ⟨by linarith, Or.inr ?_⟩
  intro e hdec hrange hsupp
  have hsqE : SquareTests id (L - t.sum) e :=
    residual_squareTests hdec (fun y hy => (hrange y hy).1) hsupp
  have hsum : t.sum = chosen.sum + restM.sum := by
    rw [hperm.sum_eq, List.sum_append]
  have hcomp' : SquareTests id (L - chosen.sum) (restM ++ e) := by
    refine squareTests_append id _ restM e hcomp ?_
    rw [List.map_id, show L - chosen.sum - restM.sum = L - t.sum by rw [hsum]; ring]
    exact hsqE
  have hfull : SquareTests id L (t ++ e) := by
    refine squareTests_append id L t e hsq ?_
    rw [List.map_id]; exact hsqE
  have hp : (t ++ e).Perm (chosen ++ (restM ++ e)) := by
    rw [← List.append_assoc]; exact hperm.append_right e
  intro u hu₁ hu₂
  have hcrit' : CriticalInterval (1 + δ) (L + 2 * δ) ((chosen.map id).sum) := by
    rwa [List.map_id]
  have hfull' : SquareTests id (L + 2 * δ - 2 * δ) (t ++ e) := by
    rwa [show L + 2 * δ - 2 * δ = L by ring]
  have hcomp'' :
      SquareTests id (L + 2 * δ - 2 * δ - (chosen.map id).sum) (restM ++ e) := by
    rwa [List.map_id, show L + 2 * δ - 2 * δ = L by ring]
  obtain ⟨l, m, r, hlmr, hb⟩ := selected_factorization id (t ++ e) chosen (restM ++ e) hp
    (δ := δ) (aR := 1 + δ) (T := L + 2 * δ) (u₀ := u - δ)
    hδ.le hδmax (by linarith) (by linarith) (by linarith) (by linarith) hcrit' hfull' hcomp''
  refine ⟨l, m, r, hlmr, ?_⟩
  simpa only [List.map_id] using hb

/-- Lichtman Proposition 6.1, one-variable cap: a level `L` with
`L + 2δ ≤ ϑ_{1+δ}(t₁)` and the mark square tests at `L` is legal. -/
theorem legalLevel_of_oneCap {δ L z t₁ : ℝ} {k : ℕ} {upper : Bool} {ts : List ℝ}
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100000) (hL : L + 2 * δ ≤ 3 / 5) (hL3 : 1 / 3 ≤ L)
    (hcap : L + 2 * δ ≤ oneCap (1 + δ) t₁)
    (hsq : SquareTests id L (t₁ :: ts)) :
    LegalLevel δ k upper L (t₁ :: ts) z := by
  refine legalLevel_of_selected (chosen := [t₁]) (restM := ts) hδ hδmax hL hL3
    (by simp) ?_ hsq ?_
  · simpa using (criticalInterval_iff_cap _ _ _).mpr hcap
  · simpa using hsq.2

/-- Below-half levels on rank-one boxes (original prime sequence): legal by
Bombieri–Vinogradov, no factorization needed. -/
theorem legalLevel_belowHalf {δ L z : ℝ} {upper : Bool} {t : List ℝ}
    (hL : L ≤ 1 / 2 - δ) : LegalLevel δ 1 upper L t z :=
  ⟨by linarith, Or.inl ⟨rfl, hL⟩⟩

/-- Lichtman Proposition 6.1, three-variable branch `w(t₁,t₂,t₃)` of (6.4)
(case (iv) of Lichtman's proof, via Lemma 6.4): for `t₁ ≤ μ` (in the form
`4t₁ + (1+δ)θ ≤ 1`) a level with `L + 4δ ≤ w_{1+δ}(t₁, t₂, z₃)` is legal,
where `z₃` bounds every later exponent (the remaining marks and the residual
cutoff `z`).  Below `(1+t₁)/2` the one-variable cap applies instead. -/
theorem legalLevel_of_threeW {δ L z z₃ t₁ t₂ : ℝ} {k : ℕ} {upper : Bool} {ts : List ℝ}
    (hδ : 0 < δ) (hδmax : δ ≤ 1 / 100000) (hL : L + 2 * δ ≤ 3 / 5) (hL2 : 1 / 2 ≤ L)
    (ht₁ : 4 * t₁ + (1 + δ) * theta ≤ 1)
    (hw : L + 4 * δ ≤ threeW (1 + δ) t₁ t₂ z₃)
    (hz₃ : 0 ≤ z₃) (hzz : z ≤ z₃) (hts : ∀ q ∈ ts, q ≤ z₃)
    (hsq : SquareTests id L (t₁ :: t₂ :: ts)) :
    LegalLevel δ k upper L (t₁ :: t₂ :: ts) z := by
  by_cases hm : L + 2 * δ ≤ (1 + t₁) / 2
  · refine legalLevel_of_oneCap hδ hδmax hL (by linarith) ?_ hsq
    rw [oneCap_small (by linarith) ht₁]; exact hm
  · replace hm : (1 + t₁) / 2 < L + 2 * δ := lt_of_not_ge hm
    have hcap : L + 4 * δ ≤ 1 - 2 * t₂ := by
      unfold threeW activation at hw
      split at hw
      · exact hw.trans ((min_le_right _ _).trans (min_le_right _ _))
      · linarith
    refine ⟨by linarith, Or.inr ?_⟩
    intro e hdec hrange hsupp
    have hsqE : SquareTests id (L - (t₁ :: t₂ :: ts).sum) e :=
      residual_squareTests hdec (fun y hy => (hrange y hy).1) hsupp
    have hfull : SquareTests id L ((t₁ :: t₂ :: ts) ++ e) := by
      refine squareTests_append id L _ e hsq ?_
      rw [List.map_id]; exact hsqE
    have hrest : SquareTests id (L - t₁ - t₂) (ts ++ e) := hfull.2.2
    have hrest' : SquareTests id (L + 2 * δ - 2 * δ - (id t₁ + id t₂)) (ts ++ e) := by
      rw [show L + 2 * δ - 2 * δ - (id t₁ + id t₂) = L - t₁ - t₂ by simp only [id]; ring]
      exact hrest
    have hsmall : ∀ q ∈ ts ++ e, id q ≤ z₃ := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hts q hq
      · exact ((hrange q hq).2.le).trans hzz
    intro u hu₁ hu₂
    obtain ⟨l, m, r, hlmr, hb⟩ := threeW_factorization id ((t₁ :: t₂ :: ts) ++ e) (ts ++ e)
      t₁ t₂ (List.Perm.refl _) (δ := δ) (aR := 1 + δ) (T := L + 2 * δ) (A := u - δ) (z := z₃)
      hδ.le hδmax (by linarith) hL (by linarith) (by linarith) hz₃ (by simp only [id]; linarith)
      (by simp only [id]; linarith) (by simp only [id]; linarith) hsmall hrest'
    exact ⟨l, m, r, hlmr, by simpa only [List.map_id] using hb⟩

end Goldbach1745928.V7.Transfer
