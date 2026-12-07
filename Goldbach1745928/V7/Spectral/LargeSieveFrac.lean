import AnalyticNumberTheory.LargeSieve.WellSpaced

/-!
# Large sieve for Kloosterman fractions at the cusp `∞` of `Γ₀(q)` (owner: spec1)

For the cusp `∞` of `Γ₀(q)` the double cosets with lower-left entry `c` are the reduced
fractions `d/c`, `q ∣ c`.  Two distinct such fractions with `c, c' ≤ G` satisfy
`‖d/c - d'/c'‖ ≥ q / G²` (the numerator `dc' - d'c` is a nonzero multiple of `q`), so the
well-spaced large sieve of goldbach-lean gives

`∑_{c ≤ G, q ∣ c} ∑_{d mod c, (d,c)=1} |∑_{M<n≤M+N} b_n e(nd/c)|² ≤ (N + O(log G) G²/q) ‖b‖²`.

This is the `q`-saving large sieve used in the geometric half of DI Theorem 2.
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral

open AnalyticNumberTheory.LargeSieve

/-- Lower bound for the distance to the nearest integer from lower bounds against all
integer translates. -/
lemma le_distToInt_of_forall {z δ : ℝ} (h : ∀ k : ℤ, δ ≤ |z - k|) : δ ≤ distToInt z := by
  unfold distToInt
  refine le_min ?_ ?_
  · have := h ⌊z⌋
    rwa [Int.fract, abs_of_nonneg (sub_nonneg.mpr (Int.floor_le z))] at *
  · have := h (⌊z⌋ + 1)
    have h1 : z - ((⌊z⌋ + 1 : ℤ) : ℝ) < 0 := by
      push_cast; linarith [Int.lt_floor_add_one z]
    rw [abs_of_neg h1] at this
    rw [Int.fract]; push_cast at this; linarith

/-- The finset of Kloosterman fractions at `∞` of level `q`: pairs `(c, d)` with
`1 ≤ c ≤ G`, `q ∣ c`, `0 ≤ d < c`, `(d, c) = 1`. -/
def fracPairs (q G : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 G ×ˢ Finset.range G).filter
    (fun p => q ∣ p.1 ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1)

lemma mem_fracPairs {q G : ℕ} {p : ℕ × ℕ} :
    p ∈ fracPairs q G ↔ (1 ≤ p.1 ∧ p.1 ≤ G) ∧ q ∣ p.1 ∧ p.2 < p.1 ∧ Nat.Coprime p.2 p.1 := by
  unfold fracPairs
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨hc, -⟩, h⟩; exact ⟨hc, h⟩
  · rintro ⟨hc, hq, hd, hcop⟩; exact ⟨⟨hc, by omega⟩, hq, hd, hcop⟩

/-- The point `d/c` of a pair. -/
def fracPt (p : ℕ × ℕ) : ℝ := (p.2 : ℝ) / p.1

lemma fracPt_injOn (q G : ℕ) : Set.InjOn fracPt (fracPairs q G : Set (ℕ × ℕ)) := by
  rintro ⟨c, d⟩ hp ⟨c', d'⟩ hp' h
  rw [Finset.mem_coe, mem_fracPairs] at hp hp'
  simp only [fracPt] at h
  have hc : (0 : ℝ) < c := by exact_mod_cast hp.1.1
  have hc' : (0 : ℝ) < c' := by exact_mod_cast hp'.1.1
  rw [div_eq_div_iff hc.ne' hc'.ne'] at h
  have hN : d * c' = d' * c := by exact_mod_cast h
  have h1 : c ∣ c' := (Nat.Coprime.symm hp.2.2.2).dvd_of_dvd_mul_left ⟨d', by rw [hN]; ring⟩
  have h2 : c' ∣ c := (Nat.Coprime.symm hp'.2.2.2).dvd_of_dvd_mul_left ⟨d, by rw [← hN]; ring⟩
  have hcc : c = c' := Nat.dvd_antisymm h1 h2
  subst hcc
  have : d = d' := Nat.eq_of_mul_eq_mul_right hp.1.1 hN
  rw [this]

lemma fracPt_mem_Ico {q G : ℕ} {p : ℕ × ℕ} (hp : p ∈ fracPairs q G) :
    0 ≤ fracPt p ∧ fracPt p < 1 := by
  rw [mem_fracPairs] at hp
  have hc : (0 : ℝ) < p.1 := by exact_mod_cast hp.1.1
  refine ⟨by unfold fracPt; positivity, ?_⟩
  unfold fracPt
  rw [div_lt_one hc]; exact_mod_cast hp.2.2.1

/-- Spacing of Kloosterman fractions at `∞`: `‖d/c - d'/c'‖ ≥ q/G²`. -/
lemma fracPt_spaced {q G : ℕ} {p p' : ℕ × ℕ} (hp : p ∈ fracPairs q G)
    (hp' : p' ∈ fracPairs q G) (hne : fracPt p ≠ fracPt p') :
    (q : ℝ) / (G : ℝ) ^ 2 ≤ distToInt (fracPt p - fracPt p') := by
  obtain ⟨h0, h1⟩ := fracPt_mem_Ico hp
  obtain ⟨h0', h1'⟩ := fracPt_mem_Ico hp'
  rw [mem_fracPairs] at hp hp'
  obtain ⟨⟨hc1, hcG⟩, hqc, -, -⟩ := hp
  obtain ⟨⟨hc1', hcG'⟩, hqc', -, -⟩ := hp'
  apply le_distToInt_of_forall
  intro k
  have hc : (0 : ℝ) < p.1 := by exact_mod_cast hc1
  have hc' : (0 : ℝ) < p'.1 := by exact_mod_cast hc1'
  set A : ℤ := (p.2 : ℤ) * p'.1 - (p'.2 : ℤ) * p.1 - k * p.1 * p'.1 with hA
  have hAeq : fracPt p - fracPt p' - k = (A : ℝ) / ((p.1 : ℝ) * p'.1) := by
    rw [hA]; unfold fracPt; push_cast; field_simp
  have hqA : (q : ℤ) ∣ A := by
    obtain ⟨u, hu⟩ := hqc; obtain ⟨v, hv⟩ := hqc'
    rw [hA, hu, hv]; push_cast; exact ⟨p.2 * v - p'.2 * u - k * u * q * v, by ring⟩
  have hA0 : A ≠ 0 := by
    intro h
    rw [h, Int.cast_zero, zero_div] at hAeq
    have hk : fracPt p - fracPt p' = k := by linarith
    have hk1 : (k : ℝ) < 1 := by linarith
    have hk2 : (-1 : ℝ) < k := by linarith
    have : k = 0 := by
      have a1 : k < 1 := by exact_mod_cast hk1
      have a2 : -1 < k := by exact_mod_cast hk2
      omega
    subst this; apply hne; simp at hk; linarith
  have hqle : (q : ℝ) ≤ |(A : ℝ)| := by
    have := Int.le_of_dvd (abs_pos.mpr hA0) ((dvd_abs _ _).mpr hqA)
    exact_mod_cast this
  rw [hAeq, abs_div, abs_of_pos (mul_pos hc hc')]
  have hGG : (p.1 : ℝ) * p'.1 ≤ (G : ℝ) ^ 2 := by
    have : (p.1 : ℝ) ≤ G := by exact_mod_cast hcG
    have : (p'.1 : ℝ) ≤ G := by exact_mod_cast hcG'
    nlinarith
  have hG : (0 : ℝ) < (G : ℝ) ^ 2 := lt_of_lt_of_le (mul_pos hc hc') hGG
  calc (q : ℝ) / (G : ℝ) ^ 2 ≤ |(A : ℝ)| / (G : ℝ) ^ 2 := by gcongr
    _ ≤ |(A : ℝ)| / ((p.1 : ℝ) * p'.1) := by gcongr

/-- **Large sieve for Kloosterman fractions at `∞` of `Γ₀(q)`** (with goldbach-lean's
constant `largeSieveBound N δ = N + O(log(1/δ))/δ`, `δ = q/G²`). -/
theorem fracLargeSieve_infty (q G : ℕ) (hq : 1 ≤ q) (M : ℤ) (N : ℕ) (b : ℤ → ℂ) :
    ∑ p ∈ fracPairs q G,
        ‖∑ n ∈ Finset.Icc (M + 1) (M + N), charReal ((n : ℝ) * fracPt p) * b n‖ ^ 2 ≤
      largeSieveBound N ((q : ℝ) / (G : ℝ) ^ 2) *
        ∑ n ∈ Finset.Icc (M + 1) (M + N), ‖b n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos G with hG | hG
  · subst hG
    have : fracPairs q 0 = ∅ := by
      ext p; simp only [mem_fracPairs, Finset.notMem_empty, iff_false]; omega
    rw [this, Finset.sum_empty]
    exact mul_nonneg (by unfold largeSieveBound; simp)
      (Finset.sum_nonneg fun _ _ => by positivity)
  have hδ : (0 : ℝ) < (q : ℝ) / (G : ℝ) ^ 2 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    have : (0 : ℝ) < G := by exact_mod_cast hG
    positivity
  rw [← Finset.sum_image (f := fun x : ℝ =>
      ‖∑ n ∈ Finset.Icc (M + 1) (M + N), charReal ((n : ℝ) * x) * b n‖ ^ 2)
    (fun p hp p' hp' h => fracPt_injOn q G hp hp' h)]
  refine largeSievePrimal_wellSpaced M N hδ _ ?_ b
  intro x hx y hy hxy
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hy
  exact fracPt_spaced hp hp' hxy

end Goldbach1745928.V7.Spectral
