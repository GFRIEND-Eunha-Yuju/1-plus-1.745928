import Goldbach1745928.V7.Transfer.Statement

/-!
# V7 §3, lower half: legality of the Buchstab-derived terms

* `legalLevel_upper_of_lower`: lower legality of the marks `t` at cutoff `z`
  (residual lower Rosser support: even-rank cube tests and the first square test)
  gives upper legality of the marks `t ++ [y]` at cutoff `y < z` (residual upper
  Rosser support: odd-rank cube tests at the reduced cap), provided the
  explicit square test `2y ≤ L - Σt`.  This is one Buchstab step of the Rosser tree.
* `LegalLevel.cutoff_mono`: legality survives lowering the residual cutoff.
-/

namespace Goldbach1745928.V7.Transfer

theorem legalLevel_upper_of_lower {δ L z y : ℝ} {k : ℕ} {t : List ℝ}
    (h : LegalLevel δ k false L t z) (hy0 : 0 < y) (hyz : y < z)
    (hsq : 2 * y ≤ L - t.sum) : LegalLevel δ k true L (t ++ [y]) y := by
  refine ⟨h.1, h.2.imp id fun hf e he hey hsupp => ?_⟩
  have hsupp' : ModulusFactorization.CubeTests id true (L - t.sum - y) e := by
    simpa [ResidualSupport, List.sum_append, sub_sub] using hsupp
  have hfac := hf (y :: e) ?_ ?_ ?_
  · simpa using hfac
  · exact List.Pairwise.cons (fun a ha => (hey a ha).2) he
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨hy0, hyz⟩
    · exact ⟨(hey a ha).1, (hey a ha).2.trans hyz⟩
  · refine ⟨⟨fun hc => absurd hc (by decide), by simpa using hsupp'⟩, ?_⟩
    rintro y' tl hyt
    cases hyt
    simpa using hsq

theorem LegalLevel.cutoff_mono {δ L z ξ : ℝ} {k : ℕ} {upper : Bool} {t : List ℝ}
    (h : LegalLevel δ k upper L t z) (hξ : ξ ≤ z) : LegalLevel δ k upper L t ξ :=
  ⟨h.1, h.2.imp id fun hf e he hey hsupp =>
    hf e he (fun a ha => ⟨(hey a ha).1, (hey a ha).2.trans_le hξ⟩) hsupp⟩

theorem ofFn_succ_last {r : ℕ} (t : Fin (r + 1) → ℝ) :
    List.ofFn t = List.ofFn (Fin.init t) ++ [t (Fin.last r)] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

end Goldbach1745928.V7.Transfer
