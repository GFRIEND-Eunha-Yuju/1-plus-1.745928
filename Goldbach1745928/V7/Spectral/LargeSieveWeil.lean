import Goldbach1745928.V7.Spectral.LargeSieveInfty
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompleteWeil

/-!
# Weil bound for `S_{∞∞}(m,n;c)` (owner: spec1)

Bridge `kloostermanSum q 1 1 = kloosterman = completeKloosterman` (goldbach-lean), then
`completeKloosterman_weil_zmod`: `|S(m,n;c)| ≤ τ(c) (m,n,c)^{1/2} c^{1/2}`.
-/

noncomputable section
open Finset
namespace Goldbach1745928.V7.Spectral
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

lemma stdAddChar_eq_eAdd (c : ℕ) [NeZero c] (j : ℤ) :
    ZMod.stdAddChar (j : ZMod c) = eAdd ((j : ℝ) / c) := by
  rw [ZMod.stdAddChar_coe]; unfold eAdd; congr 1; push_cast; ring

lemma kloosterman_eq_complete (c : ℕ) [NeZero c] (m n : ℤ) :
    kloosterman m n c = completeKloosterman c (m : ZMod c) n := by
  unfold completeKloosterman reciprocalPhase kloosterman
  have hc : 0 < c := Nat.pos_of_ne_zero (NeZero.ne c)
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : ZMod c => IsUnit u)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter (fun u : ZMod c => ¬ IsUnit u))
    (fun u hu => by simp [(Finset.mem_filter.mp hu).2]), add_zero]
  refine Finset.sum_nbij' (fun x => (x : ZMod c)) (fun u => u.val) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨Finset.mem_univ _, (ZMod.isUnit_iff_coprime x c).mpr hx.2⟩
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢
    refine ⟨ZMod.val_lt u, ?_⟩
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hu.2
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hx.1]
  · intro u _; simp
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    have hu : IsUnit (x : ZMod c) := (ZMod.isUnit_iff_coprime x c).mpr hx.2
    rw [if_pos hu]
    have e1 : (m : ZMod c) * (x : ZMod c) = (((m * x : ℤ)) : ZMod c) := by push_cast; ring
    have e2 : (n : ZMod c) * (x : ZMod c)⁻¹ = (((n * (invMod x c : ℕ) : ℤ)) : ZMod c) := by
      push_cast; unfold invMod; rw [ZMod.natCast_zmod_val]
    rw [e1, e2, stdAddChar_eq_eAdd, stdAddChar_eq_eAdd, ← Kl.eAdd_add]
    congr 1; push_cast; ring

/-- Weil bound for `S_{∞∞}(m,n;c)`. -/
theorem norm_kloostermanSum_one_le {q c : ℕ} (hc : 0 < c) (hq : q ∣ c) (m n : ℤ) :
    ‖kloostermanSum q 1 1 m n c‖ ≤
      (c.divisors.card : ℝ) * Real.sqrt (c.gcd ((m : ZMod c).val.gcd n.natAbs)) *
        Real.sqrt c := by
  have : NeZero c := ⟨hc.ne'⟩
  rw [kloostermanSum_one_eq hc hq, kloosterman_eq_complete]
  exact completeKloosterman_weil_zmod c _ n

end Goldbach1745928.V7.Spectral
