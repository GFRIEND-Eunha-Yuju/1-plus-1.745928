import Goldbach1745928.V7.Upper.BoxTerms

/-! # Helpers for `smallCount_sum_le` (BoxBuchstab.lean) -/

open Finset Filter Asymptotics
open scoped Classical

namespace Goldbach1745928.V7.Upper

open Transfer

/-- At most `k^k` tuples of a box have a given product. -/
theorem fiber_card_le {k : ℕ} (b : Box k) (m : ℕ) :
    #{p ∈ b.tuples | ∏ j, p j = m} ≤ k ^ k := by
  by_cases hne : ({p ∈ b.tuples | ∏ j, p j = m} : Finset _).Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    obtain ⟨hp0b, hp0m⟩ := mem_filter.mp hp0
    have hprime : ∀ (p : Fin k → ℕ), p ∈ b.tuples → ∀ i, (p i).Prime := fun p hp i =>
      (mem_filter.mp (Fintype.mem_piFinset.mp hp i)).2
    have hm0 : m ≠ 0 := by
      rw [← hp0m]; exact Finset.prod_ne_zero_iff.mpr fun i _ => (hprime p0 hp0b i).ne_zero
    have hcard : #m.primeFactors ≤ k := by
      have hsub : m.primeFactors ⊆ univ.image p0 := by
        intro q hq
        have hqp := Nat.prime_of_mem_primeFactors hq
        have hqd := Nat.dvd_of_mem_primeFactors hq
        rw [← hp0m] at hqd
        obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).mp hqd
        exact mem_image.mpr ⟨i, mem_univ _,
          ((Nat.prime_dvd_prime_iff_eq hqp (hprime p0 hp0b i)).mp hi).symm⟩
      exact (card_le_card hsub).trans (card_image_le.trans (by simp))
    calc #{p ∈ b.tuples | ∏ j, p j = m}
        ≤ #(Fintype.piFinset fun _ : Fin k => m.primeFactors) := by
          apply card_le_card
          intro p hp
          obtain ⟨hpb, hpm⟩ := mem_filter.mp hp
          refine Fintype.mem_piFinset.mpr fun i => ?_
          refine Nat.mem_primeFactors.mpr ⟨hprime p hpb i, ?_, hm0⟩
          rw [← hpm]; exact Finset.dvd_prod_of_mem _ (mem_univ i)
      _ = #m.primeFactors ^ k := by simp [Fintype.card_piFinset]
      _ ≤ k ^ k := Nat.pow_le_pow_left hcard k
  · rw [not_nonempty_iff_eq_empty.mp hne]; simp

/-- Tuples of a box with all products below `N` and remainder below `z`. -/
theorem small_card_le {k : ℕ} (N : ℕ) (b : Box k) (hb : ∀ p ∈ b.tuples, ∏ i, p i < N)
    {z : ℝ} (hz : 0 ≤ z) :
    (∑ p ∈ b.tuples, if ((N - ∏ j, p j : ℕ) : ℝ) < z then (1 : ℝ) else 0) ≤
      (k ^ k : ℕ) * (z + 1) := by
  rw [sum_boole]
  set s := ({p ∈ b.tuples | ((N - ∏ j, p j : ℕ) : ℝ) < z} : Finset _)
  set t := ({m ∈ range N | ((N - m : ℕ) : ℝ) < z} : Finset ℕ)
  have h1 : #s ≤ k ^ k * #t := by
    refine card_le_mul_card_image_of_maps_to (f := fun p => ∏ j, p j) ?_ _ ?_
    · intro p hp
      obtain ⟨hpb, hpz⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (hb p hpb), hpz⟩
    · intro m _
      refine le_trans (card_le_card ?_) (fiber_card_le b m)
      intro p hp
      simp only [s, mem_filter] at hp ⊢
      exact ⟨hp.1.1, hp.2⟩
  have h2 : #t ≤ ⌈z⌉₊ := by
    have : (t.image fun m => N - m) ⊆ range ⌈z⌉₊ := by
      intro d hd
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hd
      exact mem_range.mpr (Nat.lt_ceil.mpr (mem_filter.mp hm).2)
    rw [← card_image_of_injOn (f := fun m => N - m)]
    · exact (card_le_card this).trans (by simp)
    · intro a ha c hc hac
      have := mem_range.mp (mem_filter.mp ha).1
      have := mem_range.mp (mem_filter.mp hc).1
      simp only at hac; omega
  have h3 : (⌈z⌉₊ : ℝ) ≤ z + 1 := (Nat.ceil_lt_add_one hz).le
  have : (#s : ℝ) ≤ (k ^ k : ℕ) * (#t : ℝ) := by exact_mod_cast h1
  have h2' : (#t : ℝ) ≤ ⌈z⌉₊ := by exact_mod_cast h2
  calc (#s : ℝ) ≤ (k ^ k : ℕ) * (#t : ℝ) := this
    _ ≤ (k ^ k : ℕ) * (z + 1) := by gcongr; exact h2'.trans h3

theorem small_asymp {ρ' : ℝ} (hρ' : ρ' < 1) (C K c : ℝ) (hK : 0 < K) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Real.log N ^ C * K * ((N : ℝ) ^ ρ' + 1) ≤ c * (N / Real.log N ^ 2) := by
  set a := max ρ' 0
  have hs : 0 < 1 - a := by simp only [a]; rcases le_total ρ' 0 with h | h <;> simp [h] ; linarith
  have hO := (isLittleO_log_rpow_rpow_atTop (C + 2) hs).bound (c := c / (2 * K)) (by positivity)
  have hev : ∀ᶠ x : ℝ in atTop, Real.log x ^ C * K * (x ^ ρ' + 1) ≤ c * (x / Real.log x ^ 2) := by
    filter_upwards [hO, eventually_ge_atTop (3 : ℝ)] with x hx hx3
    have hx0 : 0 < x := by linarith
    have hl : 0 < Real.log x := Real.log_pos (by linarith)
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hx
    rw [Real.rpow_add hl, Real.rpow_two] at hx
    have hxa : x ^ ρ' + 1 ≤ 2 * x ^ a := by
      have h1 : x ^ ρ' ≤ x ^ a := Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left _ _)
      have h2 : (1 : ℝ) ≤ x ^ a := Real.one_le_rpow (by linarith) (le_max_right _ _)
      linarith
    have hxs : x = x ^ (1 - a) * x ^ a := by
      rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
    have hlC : 0 ≤ Real.log x ^ C := by positivity
    calc Real.log x ^ C * K * (x ^ ρ' + 1) ≤ Real.log x ^ C * K * (2 * x ^ a) := by gcongr
      _ = 2 * K * (Real.log x ^ C * Real.log x ^ 2) * x ^ a / Real.log x ^ 2 := by
          field_simp
      _ ≤ 2 * K * (c / (2 * K) * x ^ (1 - a)) * x ^ a / Real.log x ^ 2 := by
          gcongr
      _ = c * ((x ^ (1 - a) * x ^ a) / Real.log x ^ 2) := by field_simp
      _ = c * (x / Real.log x ^ 2) := by rw [← hxs]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  exact ⟨N₀, hN₀⟩

end Goldbach1745928.V7.Upper
