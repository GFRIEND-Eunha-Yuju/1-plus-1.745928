import Goldbach1745928.V7.Transfer.UpperFinC

/-!
# Upper certificate (A): small helpers for the fixed-parameter assembly

`append_inj`: tuples of a mark box appended with an inner residual box are injective.
`bad_md_le`: the bad-box bracket is at most `5q`.  Eventual facts in `N`, and the
facts on the FL level `flLevel N ε`.
-/

open Filter Finset
open scoped Topology Classical

namespace Goldbach1745928.V7.Transfer

theorem append_strictAnti {r j n m₀ : ℕ} (hn : 0 < n) {Z cap : ℝ} {Bm : EBox r}
    {S : Set (Fin r → ℝ)} (hS : ∀ t ∈ S, StrictAnti t) (hBm : Bm.set ⊆ S)
    (hZa : ∀ i, Z + 1 / n ≤ Bm.a i) {B : EBox j} (hB : B ∈ SmG n m₀ Z cap j) :
    ∀ t ∈ (Bm.append B).set, StrictAnti t := by
  obtain ⟨idx, hidx, rfl⟩ := Finset.mem_image.mp hB
  obtain ⟨-, hsa, hZ, -⟩ := (Finset.mem_filter.mp hidx).2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  intro t ht
  have hu : (fun i => t (Fin.castAdd j i)) ∈ Bm.set := fun i => by
    have := ht (Fin.castAdd j i)
    simpa [EBox.append] using this
  have hv : ∀ i, (idx i : ℝ) / n < t (Fin.natAdd r i) ∧ t (Fin.natAdd r i) ≤ ((idx i : ℝ) + 1) / n :=
    fun i => by
      have := ht (Fin.natAdd r i)
      simpa [EBox.append, gridBox] using this
  have hua := hS _ (hBm hu)
  intro a b hab
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b =>
      have : (Fin.castAdd j a : ℕ) < Fin.castAdd j b := hab
      exact hua (by simpa using this)
    | right b =>
      have h1 := (hv b).2
      have h2 := hZ b
      have h3 := hZa a
      have h4 := (hu a).1
      simp only at h4
      linarith [one_div_pos.mpr hn']
  | right a =>
    induction b using Fin.addCases with
    | left b =>
      exfalso
      have : (Fin.natAdd r a : ℕ) < Fin.castAdd j b := hab
      simp at this; omega
    | right b =>
      have hab' : a < b := by
        have : (Fin.natAdd r a : ℕ) < Fin.natAdd r b := hab
        simp at this; exact this
      have hlt : idx b < idx a := hsa hab'
      have : ((idx b : ℝ) + 1) ≤ idx a := by exact_mod_cast hlt
      have h1 := (hv b).2
      have h2 := (hv a).1
      have : ((idx b : ℝ) + 1) / n ≤ (idx a : ℝ) / n := div_le_div_of_nonneg_right this hn'.le
      linarith

theorem append_inj {r j n m₀ N : ℕ} (hN : 1 < N) (hn : 0 < n) {Z cap : ℝ} {Bm : EBox r}
    {S : Set (Fin r → ℝ)} (hS : ∀ t ∈ S, StrictAnti t) (hBm : Bm.set ⊆ S)
    (hZa : ∀ i, Z + 1 / n ≤ Bm.a i) {B : EBox j} (hB : B ∈ SmG n m₀ Z cap j)
    {τ : Fin (r + j) → ℕ} (hτ : τ ∈ (Bm.append B).tuples N) : Function.Injective τ :=
  (strictAnti_of_expVec hN
    (append_strictAnti hn hS hBm hZa hB _ (Finset.mem_filter.mp hτ).2)).injective

theorem bad_md_le {X A θ β : ℝ} {q : ℕ} (hX : 0 ≤ X) (hA : 0 ≤ A) (hθ : 0 < θ) (hθ2 : θ ≤ 1 / 2)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1) :
    X * ((1 + θ) * A / (1 / (q : ℝ))) * (1 + θ + (1 + θ) * β) ≤ X * A * (5 * q) := by
  have hq : (0 : ℝ) ≤ q := by positivity
  have e : X * ((1 + θ) * A / (1 / (q : ℝ))) * (1 + θ + (1 + θ) * β) =
      (X * A * q) * ((1 + θ) ^ 2 * (1 + β)) := by
    rcases eq_or_lt_of_le hq with h | h
    · rw [← h]; simp
    · field_simp
  rw [e, show X * A * (5 * q) = (X * A * q) * 5 by ring]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith

theorem eventually_two_le_rpow {a : ℝ} (ha : 0 < a) : ∀ᶠ N : ℕ in atTop, 2 ≤ (N : ℝ) ^ a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 2)

theorem eventually_log_ratio {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ N : ℕ in atTop, Real.log 2 / Real.log N ≤ μ / 2 := by
  have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (max 1 (2 * Real.log 2 / μ)))
  filter_upwards [h] with N hN
  simp only [Function.comp] at hN
  have h1 : (0 : ℝ) < Real.log N := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hN)
  rw [div_le_iff₀ h1]
  have h2 := (le_max_right _ _).trans hN
  rw [div_le_iff₀ hμ] at h2
  linarith

theorem one_lt_flLevel {N : ℕ} {ε : ℝ} (h2 : 2 ≤ (N : ℝ) ^ ε) : 1 < flLevel N ε := by
  unfold flLevel
  have : 1 ≤ ⌊(N : ℝ) ^ ε / 2⌋₊ := Nat.le_floor (by push_cast; linarith)
  omega

theorem flP_lt_flLevel {N : ℕ} {ξ ε : ℝ} (_hN : 1 < N) (h : 2 * (N : ℝ) ^ ξ ≤ (N : ℝ) ^ ε) :
    ∀ p ∈ (flP N ξ).primeFactors, p < flLevel N ε := by
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hlt := ((prime_dvd_flP hpp).mp (Nat.dvd_of_mem_primeFactors hp)).1
  have : (p : ℝ) < ⌊(N : ℝ) ^ ε / 2⌋₊ + 1 := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ ε / 2)
    linarith
  unfold flLevel
  exact_mod_cast this

theorem two_rpow_le {N : ℕ} {ξ ε : ℝ} (hN : 1 < N) (h : 2 ≤ (N : ℝ) ^ (ε - ξ)) :
    2 * (N : ℝ) ^ ξ ≤ (N : ℝ) ^ ε := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have : (N : ℝ) ^ ε = (N : ℝ) ^ (ε - ξ) * (N : ℝ) ^ ξ := by
    rw [← Real.rpow_add hN0]; ring_nf
  rw [this]
  exact mul_le_mul_of_nonneg_right h (by positivity)

end Goldbach1745928.V7.Transfer
