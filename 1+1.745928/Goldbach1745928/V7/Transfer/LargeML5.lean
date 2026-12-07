import Goldbach1745928.V7.Transfer.LargeML4

/-!
# V7 §3.8: the bound for one dyadic piece of a medium cell
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.V7.Lichtman

/-- **One dyadic piece** of a medium cell. -/
theorem mpiece_le {δ ε ε₀ A' C X₀ Bl lam : ℝ} {B' : ℕ} {K : ℝ → ℝ} {N Q r : ℕ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hεδ : ε ≤ δ / 100) (hA' : 0 < A')
    (hH : Prop52SpecB ε A' C X₀ B' K)
    (hN2 : 2 ≤ N) (hLB : 4 * Real.log N ^ Bl ≤ (N : ℝ) ^ (ε / 8))
    (hLBN : 4 * Real.log N ^ Bl * (N : ℝ) ^ (1 / 3 + δ / 4) ≤ N)
    (hX : X₀ ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    (hz : ∀ x : ℝ, (N : ℝ) ^ (1 / 2 : ℝ) ≤ x → x ≤ N → z0 x ≤ z0 N)
    (α : ℕ → ℝ) (αC : ℕ → ℂ) (hlam : 0 ≤ lam)
    (hαeq : ∀ n, ((α n : ℝ) : ℂ) = (lam : ℂ) * αC n)
    (hαn : ∀ n, ‖αC n‖ ≤ 1) (hαr : ∀ n, αC n ≠ 0 → AllPrimeFactorsGt (z0 N) n)
    (hSW : SiegelWalfiszAt αC ((2 : ℝ) ^ r / 2) B' K)
    (β : ℕ → ℝ) (hβ : ∀ m, |β m| ≤ 1)
    (hprod : ∀ a m, α a ≠ 0 → β m ≠ 0 →
      (N : ℝ) / Real.log N ^ Bl ≤ (a * m : ℕ) ∧ a * m < N)
    (hU3 : (N : ℝ) ^ (3 * δ) ≤ (2 : ℝ) ^ r / 2) (hUhi : (2 : ℝ) ^ r ≤ (N : ℝ) ^ (1 / 3 + δ / 4))
    {P : Piece} (hP : P.Legal δ ε₀ N Q) {la lb lc : List (Option Cell)}
    (hperm : P.items.Perm (la ++ lb ++ lc))
    (hfb : ModulusFactorization.FactorBounds δ (1 + δ)
      (Real.log ((2 : ℝ) ^ r / 2) / Real.log N - δ) (la.map (itemExp N P)).sum
      (lb.map (itemExp N P)).sum (lc.map (itemExp N P)).sum)
    (r₁ r₂ r₃ r₄ : ℕ) :
    |mpiece N r α β (grp N P la) (grp N P lb) (grp N P lc) r₁ r₂ r₃ r₄| ≤
      (P.cells.length.factorial : ℝ) ^ 3 * lam *
        (|C| * 2 ^ A' * ((N : ℝ) / Real.log N ^ A')) := by
  set G : ℝ := (P.cells.length.factorial : ℝ) with hGdef
  have hG : 0 < G := by positivity
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hRHS : 0 ≤ G ^ 3 * lam * (|C| * 2 ^ A' * ((N : ℝ) / Real.log N ^ A')) := by
    have : 0 ≤ Real.log N := Real.log_nonneg hN1.le
    positivity
  by_cases hT : mpiece N r α β (grp N P la) (grp N P lb) (grp N P lc) r₁ r₂ r₃ r₄ = 0
  · rw [hT, abs_zero]; exact hRHS
  -- witnesses
  obtain ⟨q₁, hq₁, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  obtain ⟨q₂, hq₂, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨q₃, hq₃, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  obtain ⟨m, hm, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
  have hA : grp N P la q₁ ≠ 0 := fun h => h4 (by rw [h]; ring)
  have hB : grp N P lb q₂ ≠ 0 := fun h => h4 (by rw [h]; ring)
  have hC : grp N P lc q₃ ≠ 0 := fun h => h4 (by rw [h]; ring)
  have hβm : β m ≠ 0 := fun h => h4 (by rw [h]; ring)
  have hsa : ∑ a ∈ dy r, α a * kern N (q₁ * q₂ * q₃) (a * m) ≠ 0 := fun h => h4 (by rw [h]; ring)
  obtain ⟨a, ha, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsa
  have hαa : α a ≠ 0 := fun h => h5 (by rw [h]; ring)
  obtain ⟨sa1, sa2, sa3⟩ := grp_supp hN2 hP la hA
  obtain ⟨sb1, sb2, sb3⟩ := grp_supp hN2 hP lb hB
  obtain ⟨sc1, sc2, sc3⟩ := grp_supp hN2 hP lc hC
  rw [mem_dy] at hq₁ hq₂ hq₃ hm ha
  obtain ⟨hPt, hnm⟩ := hprod a m hαa hβm
  set U : ℝ := (2 : ℝ) ^ r / 2 with hUdef
  set M : ℝ := (2 : ℝ) ^ r₄ / 2 with hMdef
  have hU1 : 1 ≤ U := le_trans (Real.one_le_rpow hN1.le (by linarith)) hU3
  have hUa : U < a := ha.1
  have haU : (a : ℝ) ≤ 2 * U := by rw [hUdef]; linarith [ha.2]
  have hUN : U ≤ (N : ℝ) ^ (1 / 3 + δ / 4) := by rw [hUdef]; linarith
  have hM0 : 0 < M := by positivity
  have hnm' : ((a * m : ℕ) : ℝ) < N := by exact_mod_cast hnm
  set x : ℝ := U * M with hxdef
  have hLB0 : 0 < 4 * Real.log N ^ Bl := by
    have : 0 < Real.log N := Real.log_pos hN1
    positivity
  have hx4 : (N : ℝ) / (4 * Real.log N ^ Bl) ≤ x := by
    have hm2 : (m : ℝ) ≤ 2 * M := by rw [hMdef]; linarith [hm.2]
    have : ((a * m : ℕ) : ℝ) ≤ 4 * x := by
      rw [hxdef]; push_cast
      calc (a : ℝ) * m ≤ (2 * U) * (2 * M) :=
            mul_le_mul haU hm2 (Nat.cast_nonneg _) (by linarith)
        _ = 4 * (U * M) := by ring
    have hLp : 0 < Real.log N ^ Bl := by have : 0 < Real.log N := Real.log_pos hN1; positivity
    rw [div_le_iff₀ hLB0]
    rw [div_le_iff₀ hLp] at hPt
    calc (N : ℝ) ≤ ((a * m : ℕ) : ℝ) * Real.log N ^ Bl := hPt
      _ ≤ 4 * x * Real.log N ^ Bl := mul_le_mul_of_nonneg_right this hLp.le
      _ = x * (4 * Real.log N ^ Bl) := by ring
  have hxN : x < N := by
    have : x < (a : ℝ) * m := by
      rw [hxdef]; exact mul_lt_mul'' hUa hm.1 (by linarith) hM0.le
    push_cast at hnm'; linarith
  have hxlo : (N : ℝ) ^ (1 - ε / 8) ≤ x := by
    refine le_trans ?_ hx4
    rw [Real.rpow_sub hN0, Real.rpow_one]
    exact div_le_div_of_nonneg_left hN0.le hLB0 hLB
  have hε1 : ε < 1 := by linarith
  have hxhalf : (N : ℝ) ^ (1 / 2 : ℝ) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)).trans hxlo
  have hM1 : 1 ≤ M := by
    by_contra hM
    push Not at hM
    have : x < (N : ℝ) ^ (1 / 3 + δ / 4) := by
      rw [hxdef]
      calc U * M < U * 1 := mul_lt_mul_of_pos_left hM (by linarith)
        _ ≤ _ := by rw [mul_one]; exact hUN
    have h' : (N : ℝ) / (4 * Real.log N ^ Bl) ≥ (N : ℝ) ^ (1 / 3 + δ / 4) := by
      rw [ge_iff_le, le_div_iff₀ hLB0]; linarith
    linarith
  -- scales
  set u : ℝ := Real.log U / Real.log N
  have hUu : U = (N : ℝ) ^ u := (rpow_logDivR hN1 (by linarith)).symm
  have hQpos : ∀ r : ℕ, (0 : ℝ) < 2 ^ r / 2 := fun r => by positivity
  have hscale := prop52Scales_of_bounds (aZ := (N : ℤ)) hδ hδ1 hε hεδ hN1 hUu hfb
    (hQpos r₁) (hQpos r₂) (hQpos r₃) (hq₁.1.trans_le sa2) (hq₂.1.trans_le sb2)
    (hq₃.1.trans_le sc2) hxN.le hxlo (by simp)
  have e := mpiece_eq_prop52Sum N r α αC hαeq β (grp N P la) (grp N P lb) (grp N P lc)
    hG.ne' r₁ r₂ r₃ r₄
  have hsub := items_subperm hperm
  have hbound := hH x (hX.trans hxhalf) U M ((2 : ℝ) ^ r₁ / 2) ((2 : ℝ) ^ r₂ / 2)
    ((2 : ℝ) ^ r₃ / 2) hU1 hM1 (half_le_pow r₁) (half_le_pow r₂) (half_le_pow r₃)
    (by rw [one_mul]) (by rw [one_mul]) (N : ℤ) (by exact_mod_cast (show N ≠ 0 by omega))
    (by simpa using lt_rpow_of_lower hε hε1 hN1 hxlo) hscale
    αC (fun m => ((β m : ℝ) : ℂ))
    (fun q => ((grp N P la q / G : ℝ) : ℂ)) (fun q => ((grp N P lb q / G : ℝ) : ℂ))
    (fun q => ((grp N P lc q / G : ℝ) : ℂ)) hαn
    (fun m => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hβ m)
    (fun q => norm_ofReal_div_le hG (grp_abs_le hP hsub.1 q))
    (fun q => norm_ofReal_div_le hG (grp_abs_le hP hsub.2.1 q))
    (fun q => norm_ofReal_div_le hG (grp_abs_le hP hsub.2.2 q))
    (fun n hn p hp hpn => lt_of_le_of_lt (hz x hxhalf hxN.le) (hαr n hn p hp hpn))
    hSW
    (fun q hq => by
      have : grp N P la q ≠ 0 := fun h => hq (by simp [h])
      simpa using (grp_supp hN2 hP la this).2.2)
    (fun q hq => by
      have : grp N P lb q ≠ 0 := fun h => hq (by simp [h])
      simpa using (grp_supp hN2 hP lb this).2.2)
    (fun q hq => by
      have : grp N P lc q ≠ 0 := fun h => hq (by simp [h])
      simpa using (grp_supp hN2 hP lc this).2.2)
  have hlog := log_lower_bound (C := C) hN1 hA' hxhalf hxN.le
  have hnorm : |mpiece N r α β (grp N P la) (grp N P lb) (grp N P lc) r₁ r₂ r₃ r₄| =
      G ^ 3 * lam * ‖prop52Sum αC (fun m => ((β m : ℝ) : ℂ))
        (fun q => ((grp N P la q / G : ℝ) : ℂ)) (fun q => ((grp N P lb q / G : ℝ) : ℂ))
        (fun q => ((grp N P lc q / G : ℝ) : ℂ)) U M ((2 : ℝ) ^ r₁ / 2) ((2 : ℝ) ^ r₂ / 2)
        ((2 : ℝ) ^ r₃ / 2) (N : ℤ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (hbound.trans hlog) (by positivity)

end Goldbach1745928.V7.Transfer
