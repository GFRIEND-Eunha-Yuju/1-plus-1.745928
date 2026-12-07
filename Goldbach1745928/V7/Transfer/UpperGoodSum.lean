import Goldbach1745928.V7.Transfer.UpperIgdStmt
import Goldbach1745928.V7.Transfer.UpperIntStmt

/-!
# Upper certificate (A): the good-box sum below the integral

`good_sum_le`: if each good box value satisfies `Φ_b ≤ nc·vF(s(t))/z(t) + E` on the box, then
`∑_b ∏log(b/a)·Φ_b ≤ nc ∫_D termIntegrand vF + E ∫_D 1/∏t`.
-/

open MeasureTheory Finset

namespace Goldbach1745928.V7.Transfer

theorem good_sum_le (hGI : GridIntegralUpper) (hUI : UpperIntegrand) {F f : ℝ → ℝ}
    (hFf : SieveProfiles F f) {r : ℕ} {m : MarkedTerm r} {h c : ℝ} (hreg : m.Regular h)
    (hc : 0 < c) (hparam : ∀ t ∈ m.D, (1 + c) * m.z t ≤ m.T t - ∑ i, t i)
    {K : Set (Fin r → ℝ)} (hKD : K ⊆ m.D) (hKc : IsCompact K) {M : ℕ} (hM : 0 < M)
    (Φ : (Fin r → ℕ) → ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hΦ : ∀ b ∈ gridSel M K, ∀ t ∈ (gridBox M b).set,
      Φ b ≤ Sieve.normConst * Sieve.vF ((m.T t - ∑ i, t i) / m.z t) / m.z t + E) :
    ∑ b ∈ gridSel M K, (∏ i, Real.log ((gridBox M b).b i / (gridBox M b).a i)) * Φ b ≤
      Sieve.normConst * (∫ t in m.D, termIntegrand Sieve.vF m t) +
        E * ∫ t in m.D, (1 / ∏ i, t i) := by
  obtain ⟨hint, hnn, hint1, -⟩ := hUI F f r m h c hFf hreg hc hparam
  have hh := hreg.h_pos
  have hnc := Sieve.normConst_pos
  set g : (Fin r → ℝ) → ℝ := fun t =>
    Sieve.normConst * termIntegrand Sieve.vF m t + E * (1 / ∏ i, t i)
  have hprod : ∀ t ∈ m.D, 0 < ∏ i, t i := fun t ht =>
    Finset.prod_pos fun i _ => hh.trans_le ((hreg.mem t ht).2 i).1
  have hg : IntegrableOn g m.D := (hint.const_mul _).add (hint1.const_mul _)
  have hg0 : ∀ t ∈ m.D, 0 ≤ g t := fun t ht => by
    have := hnn t ht
    have := hprod t ht
    positivity
  have key := hGI r K m.D g h M Φ hh hM hKD hreg.measurable hKc
    (fun t ht i => ((hreg.mem t (hKD ht)).2 i).1) hg hg0 (fun b hb t ht => by
      have htD : t ∈ m.D := hKD (gridBox_set_sub hM hb ht)
      have hp := hprod t htD
      have hz : 0 < m.z t := hh.trans_le (hreg.cutoff t htD).1
      refine (hΦ b hb t ht).trans (le_of_eq ?_)
      simp only [g, termIntegrand]
      field_simp)
  refine key.trans (le_of_eq ?_)
  simp only [g]
  rw [integral_add (hint.const_mul _) (hint1.const_mul _), integral_const_mul,
    integral_const_mul]

end Goldbach1745928.V7.Transfer
