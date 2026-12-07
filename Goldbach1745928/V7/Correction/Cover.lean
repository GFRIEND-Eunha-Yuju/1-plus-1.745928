import Goldbach1745928.V7.Correction.BoxUpper

/-!
# From box upper bounds to families with a geometric outer cover

V7 §6, second paragraph: cover the original prime variables by independent
intervals and apply the product upper bound on an outer cover. `CoverBound S m`
packages the geometric input (tuple mass of the cover at most
`(m + δ) N / log N`, uncovered tuples `≤ δ N / log² N`); the theorem
`upper_of_cover` is the formal combination with `PrimeProductBoxUpper`.
-/

open Finset

namespace Goldbach1745928.V7.Correction

variable {k : ℕ}

/-- Tuples of the family whose product `m < N` has prime complement. -/
noncomputable def primeComplementTuples (S : ℕ → Finset (Fin k → ℕ)) (N : ℕ) :
    Finset (Fin k → ℕ) := by
  classical
  exact (S N).filter fun q => (∏ i, q i) < N ∧ (N - ∏ i, q i).Prime

/-- Tuples of `S N` lying in no box of `𝒞`. -/
noncomputable def uncovered (S : ℕ → Finset (Fin k → ℕ)) (N : ℕ)
    (𝒞 : Finset (ProductBox k)) : Finset (Fin k → ℕ) := by
  classical
  exact (S N).filter fun q => ∀ B ∈ 𝒞, q ∉ B.tuples

/-- Geometric outer cover of a tuple family with limiting mass `m`
(normalized by `N / log N`). -/
def CoverBound (S : ℕ → Finset (Fin k → ℕ)) (m : ℝ) : Prop :=
  ∃ κ > (0 : ℝ), ∃ β > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ A : ℕ, EventuallyEven fun N =>
    ∃ 𝒞 : Finset (ProductBox k), (𝒞.card : ℝ) ≤ Real.log N ^ A ∧
      (∀ B ∈ 𝒞, B.Admissible κ β N) ∧
      ((uncovered S N 𝒞).card : ℝ) ≤ δ * ((N : ℝ) / Real.log N ^ 2) ∧
      (∑ B ∈ 𝒞, (B.tuples.card : ℝ)) ≤ (m + δ) * ((N : ℝ) / Real.log N)

theorem primeComplementTuples_card_le (S : ℕ → Finset (Fin k → ℕ)) (N : ℕ)
    (𝒞 : Finset (ProductBox k)) :
    ((primeComplementTuples S N).card : ℝ) ≤
      (∑ B ∈ 𝒞, ((B.primeComplements N).card : ℝ)) + (uncovered S N 𝒞).card := by
  classical
  have hsub : primeComplementTuples S N ⊆
      (𝒞.biUnion fun B => B.primeComplements N) ∪ uncovered S N 𝒞 := by
    intro q hq
    simp only [primeComplementTuples, mem_filter] at hq
    by_cases hc : ∃ B ∈ 𝒞, q ∈ B.tuples
    · obtain ⟨B, hB, hqB⟩ := hc
      refine mem_union_left _ (mem_biUnion.mpr ⟨B, hB, ?_⟩)
      simp only [ProductBox.primeComplements, mem_filter]
      exact ⟨hqB, hq.2⟩
    · push Not at hc
      refine mem_union_right _ ?_
      simp only [uncovered, mem_filter]
      exact ⟨hq.1, hc⟩
  have h := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := card_biUnion_le (s := 𝒞) (t := fun B => B.primeComplements N)
  have h3 : ((primeComplementTuples S N).card : ℝ) ≤
      ((∑ B ∈ 𝒞, (B.primeComplements N).card : ℕ) : ℝ) + (uncovered S N 𝒞).card := by
    exact_mod_cast h.trans (Nat.add_le_add_right h2 _)
  simpa using h3

/-- The formal combination: a box upper bound with constant `K` and a
geometric cover of mass `m` give the asymptotic upper bound `K * m` for the
normalized prime-complement count of the family. -/
theorem upper_of_cover {K m : ℝ} (hU : PrimeProductBoxUpper K) (hK : 0 ≤ K)
    (hk₂ : 2 ≤ k) (hk : k ≤ 11) {S : ℕ → Finset (Fin k → ℕ)} (hS : CoverBound S m) :
    AsymptoticUpper (fun N => ((primeComplementTuples S N).card : ℝ) / H N) (K * m) := by
  obtain ⟨κ, hκ, β, hβ, hcov⟩ := hS
  intro ε hε
  have hc0 : 0 < universalFactor := universalFactor_pos
  set c := universalFactor with hc
  set D : ℝ := K + |m| + 2 + 1 / c with hD
  have hinv : 0 < 1 / c := by positivity
  have hD0 : 0 < D := by
    have := abs_nonneg m
    linarith
  set t : ℝ := min 1 (ε / D) with ht
  have ht0 : 0 < t := lt_min one_pos (div_pos hε hD0)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htD : t * D ≤ ε := by
    have := min_le_right 1 (ε / D)
    calc t * D ≤ ε / D * D := mul_le_mul_of_nonneg_right this hD0.le
      _ = ε := by field_simp
  obtain ⟨A, N₁, hN₁⟩ := hcov t ht0
  obtain ⟨N₂, hN₂⟩ := hU k hk₂ hk κ hκ β hβ A t ht0
  refine ⟨max 3 (max N₁ N₂), fun N hN he => ?_⟩
  have hN3 : 3 ≤ N := (le_max_left _ _).trans hN
  obtain ⟨𝒞, hcard, hadm, hunc, hmass⟩ := hN₁ N ((le_max_left _ _).trans
    ((le_max_right _ _).trans hN)) he
  have hbox := hN₂ N ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) he 𝒞 hcard hadm
  have hH : 0 < H N := H_pos (by omega)
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsing : c ≤ singularFactor N := universalFactor_le_singularFactor N
  have hspos : 0 < singularFactor N := hc0.trans_le hsing
  have hHN : (N : ℝ) / Real.log N ^ 2 ≤ H N / c := by
    rw [le_div_iff₀ hc0, H]
    have e : (N : ℝ) / Real.log N ^ 2 * c = c * N / Real.log N ^ 2 := by ring
    rw [e]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hsing hNpos.le
  have hmainH : singularFactor N / Real.log N * ((N : ℝ) / Real.log N) = H N := by
    rw [H]; field_simp
  have hKt : 0 ≤ (K + t) * (singularFactor N / Real.log N) := by positivity
  have hX := mul_le_mul_of_nonneg_left hmass hKt
  have hcount := primeComplementTuples_card_le S N 𝒞
  have hunc' : ((uncovered S N 𝒞).card : ℝ) ≤ t * (H N / c) :=
    hunc.trans (mul_le_mul_of_nonneg_left hHN ht0.le)
  have e1 : (K + t) * (singularFactor N / Real.log N) * ((m + t) * ((N : ℝ) / Real.log N)) =
      (K + t) * (m + t) * H N := by rw [← hmainH]; ring
  have e2 : t * (H N / c) = t / c * H N := by ring
  have htot : ((primeComplementTuples S N).card : ℝ) ≤
      ((K + t) * (m + t) + t + t / c) * H N := by
    rw [e1] at hX
    rw [e2] at hunc'
    have e3 : ((K + t) * (m + t) + t + t / c) * H N =
        (K + t) * (m + t) * H N + t * H N + t / c * H N := by ring
    rw [e3]
    linarith
  have hcoef : (K + t) * (m + t) + t + t / c ≤ K * m + ε := by
    have hm : m ≤ |m| := le_abs_self m
    have hexp : (K + t) * (m + t) + t + t / c = K * m + t * (K + m + t + 1 + 1 / c) := by
      field_simp; ring
    rw [hexp]
    have : t * (K + m + t + 1 + 1 / c) ≤ t * D := by
      apply mul_le_mul_of_nonneg_left _ ht0.le
      rw [hD]; linarith
    linarith
  show ((primeComplementTuples S N).card : ℝ) / H N ≤ K * m + ε
  rw [div_le_iff₀ hH]
  exact htot.trans (mul_le_mul_of_nonneg_right hcoef hH.le)

end Goldbach1745928.V7.Correction
