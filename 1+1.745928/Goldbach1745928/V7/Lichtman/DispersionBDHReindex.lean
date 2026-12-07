import Goldbach1745928.V7.Lichtman.DispersionBDHChar

/-!
# BDH helpers: reindexing `s = t u`

`∑_{s ≤ S} φ(s)⁻¹ ∑_{t ∣ s, t ≥ 2} G(t, s/t) ≤ ∑_{u ≤ S} φ(u)⁻¹ ∑_{2 ≤ t ≤ S/u} φ(t)⁻¹ G(t, u)`
for `G ≥ 0`, using `φ(t) φ(u) ≤ φ(tu)`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real AnalyticNumberTheory.LargeSieve

theorem bdh_reindex (S : ℕ) (G : ℕ → ℕ → ℝ) (hG : ∀ t u, 0 ≤ G t u) :
    ∑ s ∈ Icc 1 S, (1 / (s.totient : ℝ)) * ∑ t ∈ nonprincipalConductors s, G t (s / t) ≤
      ∑ u ∈ Icc 1 S, (1 / (u.totient : ℝ)) *
        ∑ t ∈ Icc 2 (S / u), (1 / (t.totient : ℝ)) * G t u := by
  have step1 : ∑ s ∈ Icc 1 S, (1 / (s.totient : ℝ)) * ∑ t ∈ nonprincipalConductors s, G t (s / t)
      ≤ ∑ s ∈ Icc 1 S, ∑ t ∈ nonprincipalConductors s,
          (1 / ((s / t).totient : ℝ)) * ((1 / (t.totient : ℝ)) * G t (s / t)) := by
    refine Finset.sum_le_sum fun s hs => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs).1
    have htd : t ∣ s := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ht).1
    have hst : t * (s / t) = s := Nat.mul_div_cancel' htd
    have hu0 : 0 < s / t := Nat.div_pos (Nat.le_of_dvd (by omega) htd)
      (Nat.pos_of_dvd_of_pos htd (by omega))
    have ht0 : 0 < t := Nat.pos_of_dvd_of_pos htd (by omega)
    have hφt : (0 : ℝ) < t.totient := by exact_mod_cast Nat.totient_pos.mpr ht0
    have hφu : (0 : ℝ) < (s / t).totient := by exact_mod_cast Nat.totient_pos.mpr hu0
    have hsup : ((t.totient : ℝ) * (s / t).totient) ≤ s.totient := by
      have := Nat.totient_super_multiplicative t (s / t)
      rw [hst] at this
      exact_mod_cast this
    have hG' := hG t (s / t)
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ hG'
    rw [div_mul_div_comm, one_mul, mul_comm]
    exact one_div_le_one_div_of_le (by positivity) hsup
  refine step1.trans (le_of_eq ?_)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p => ⟨p.1 / p.2, p.2⟩) (fun p => ⟨p.1 * p.2, p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨s, t⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, nonprincipalConductors,
      Finset.mem_filter, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hs1, hsS⟩, ⟨htd, -⟩, ht2⟩ := h
    have hst : t * (s / t) = s := Nat.mul_div_cancel' htd
    have hu0 : 0 < s / t := Nat.div_pos (Nat.le_of_dvd (by omega) htd) (by omega)
    refine ⟨⟨hu0, le_trans (Nat.div_le_self _ _) hsS⟩, ht2, ?_⟩
    rw [Nat.le_div_iff_mul_le hu0, hst]; exact hsS
  · rintro ⟨u, t⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc, nonprincipalConductors,
      Finset.mem_filter, Nat.mem_divisors] at h ⊢
    obtain ⟨⟨hu1, huS⟩, ht2, htS⟩ := h
    have := (Nat.le_div_iff_mul_le (by omega)).mp htS
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨dvd_mul_left t u, by positivity⟩, ht2⟩
  · rintro ⟨s, t⟩ h
    simp only [Finset.mem_sigma, nonprincipalConductors,
      Finset.mem_filter, Nat.mem_divisors] at h
    simp only [Nat.div_mul_cancel h.2.1.1]
  · rintro ⟨u, t⟩ h
    simp only [Finset.mem_sigma, Finset.mem_Icc] at h
    simp only [Nat.mul_div_cancel u (by omega : 0 < t)]
  · rintro ⟨s, t⟩ _
    rfl

end Goldbach1745928.V7.Lichtman
