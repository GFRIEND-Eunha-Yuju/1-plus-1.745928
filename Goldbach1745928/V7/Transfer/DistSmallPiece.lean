import Goldbach1745928.V7.Transfer.DistSmallSupp
import Goldbach1745928.V7.Transfer.DistSmallSum
import Goldbach1745928.V7.Transfer.DistSmallScale
import Goldbach1745928.V7.Transfer.DistSmallAsym
import Goldbach1745928.V7.Transfer.DistMean

/-!
# V7 §3.6: one dyadic piece of a small-slot box, via Lichtman Proposition 5.2

`dpiece` is the contribution of the dyadic block `q₁ ∼ Q₁, q₂ ∼ Q₂, q₃ ∼ Q₃, m ∼ M`
(`Qⱼ = 2^{rⱼ}/2`) of the three modulus groups and the rest-of-box product `m`.
If it is nonzero, its witnesses fix all scales and Proposition 5.2 applies
(`piece_eq_prop52Sum` normalizes the coefficients to be 1-bounded).
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.V7.Lichtman

/-- One dyadic piece. -/
noncomputable def dpiece {k : ℕ} (N : ℕ) (b : Box k) (i : Fin k) (A B C : ℕ → ℝ)
    (r₁ r₂ r₃ r₄ : ℕ) : ℝ :=
  ∑ q₁ ∈ dy r₁, ∑ q₂ ∈ dy r₂, ∑ q₃ ∈ dy r₃, ∑ m ∈ dy r₄,
    A q₁ * B q₂ * C q₃ * (restCnt b i m * ∑ n ∈ b.slot i, kern N (q₁ * q₂ * q₃) (n * m))

/-- The specialized conclusion of Proposition 5.2 (`c₀ = 1`, `B = 1`). -/
def Prop52Spec (ε A' C X₀ : ℝ) (K : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, X₀ ≤ x →
  ∀ N M Q₁ Q₂ Q₃ : ℝ, 1 ≤ N → 1 ≤ M → 1 / 2 ≤ Q₁ → 1 / 2 ≤ Q₂ → 1 / 2 ≤ Q₃ →
    x ≤ 1 * (N * M) → N * M ≤ 1 * x →
  ∀ a : ℤ, a ≠ 0 → (|(a : ℝ)|) < x ^ (1 + ε / 4) →
    Prop52Scales ε x N Q₁ Q₂ Q₃ a →
  ∀ α β γ lam ν : ℕ → ℂ,
    (∀ n, ‖α n‖ ≤ 1) → (∀ m, ‖β m‖ ≤ 1) →
    (∀ q, ‖γ q‖ ≤ 1) → (∀ q, ‖lam q‖ ≤ 1) → (∀ q, ‖ν q‖ ≤ 1) →
    (∀ n, α n ≠ 0 → AllPrimeFactorsGt (z0 x) n) →
    SiegelWalfiszAt α N 1 K →
    (∀ q, γ q ≠ 0 → q.Coprime a.natAbs) →
    (∀ q, lam q ≠ 0 → q.Coprime a.natAbs) →
    (∀ q, ν q ≠ 0 → q.Coprime a.natAbs) →
    ‖prop52Sum α β γ lam ν N M Q₁ Q₂ Q₃ a‖ ≤ C * x / Real.log x ^ A'

theorem rpow_logDivR {N U : ℝ} (hN : 1 < N) (hU : 0 < U) :
    N ^ (Real.log U / Real.log N) = U := by
  have hl : Real.log N ≠ 0 := (Real.log_pos hN).ne'
  rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hl, Real.exp_log hU]

theorem slotAlpha_norm_le (lo hi n : ℕ) : ‖slotAlpha lo hi n‖ ≤ 1 := by
  unfold slotAlpha; split_ifs <;> simp

theorem norm_ofReal_div_le {a G : ℝ} (hG : 0 < G) (h : |a| ≤ G) : ‖((a / G : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hG]
  exact (div_le_one hG).mpr h

theorem items_subperm {la lb lc : List (Option Cell)} {P : Piece}
    (h : P.items.Perm (la ++ lb ++ lc)) :
    la.Subperm P.items ∧ lb.Subperm P.items ∧ lc.Subperm P.items := by
  have hs : (la ++ lb ++ lc).Subperm P.items := h.symm.subperm
  refine ⟨?_, ?_, ?_⟩
  · exact ((List.sublist_append_left la lb).trans (List.sublist_append_left _ lc)).subperm.trans hs
  · exact ((List.sublist_append_right la lb).trans (List.sublist_append_left _ lc)).subperm.trans hs
  · exact (List.sublist_append_right (la ++ lb) lc).subperm.trans hs

theorem half_le_pow (r : ℕ) : (1 : ℝ) / 2 ≤ 2 ^ r / 2 := by
  have : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  linarith

/-- **One dyadic piece** of a small-slot box. -/
theorem dpiece_le {κ B δ ε ε₀ A' C X₀ : ℝ} {K : ℝ → ℝ} {k N Q : ℕ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 < ε) (hεδ : ε ≤ δ / 100) (hA' : 0 < A')
    (hSW : ∀ lo hi : ℕ, 2 ≤ lo → SiegelWalfiszAt (slotAlpha lo hi) ((lo : ℝ) - 1 / 2) 1 K)
    (hH : Prop52Spec ε A' C X₀ K)
    (hN2 : 2 ≤ N) (hLB : 4 * Real.log N ^ B ≤ (N : ℝ) ^ (ε / 8))
    (hLBN : 4 * Real.log N ^ B * (N : ℝ) ^ (1 / 3 + δ / 4) ≤ N)
    (hX : X₀ ≤ (N : ℝ) ^ (1 / 2 : ℝ))
    (hz : ∀ x : ℝ, (N : ℝ) ^ (1 / 2 : ℝ) ≤ x → x ≤ N → z0 x < (N : ℝ) ^ κ - 1 / 2)
    (b : Box k) (i : Fin k) (Pv : Fin k → ℝ)
    (hPv : ∀ j, (N : ℝ) ^ κ ≤ Pv j ∧ Pv j ≤ b.lo j ∧ (b.hi j : ℝ) ≤ 2 * Pv j + 1)
    (hprod : (N : ℝ) / Real.log N ^ B ≤ ∏ j, Pv j) (hlt : ∀ p ∈ b.tuples, ∏ j, p j < N)
    (hhi : (b.hi i : ℝ) ≤ (N : ℝ) ^ (1 / 3 + δ / 4)) (hlo2 : 2 ≤ b.lo i)
    (_hU3 : (N : ℝ) ^ (3 * δ) ≤ (b.lo i : ℝ) - 1 / 2)
    {n₀ : ℕ} (hn₀ : n₀ ∈ b.slot i)
    {P : Piece} (hP : P.Legal δ ε₀ N Q) {la lb lc : List (Option Cell)}
    (hperm : P.items.Perm (la ++ lb ++ lc))
    (hfb : ModulusFactorization.FactorBounds δ (1 + δ)
      (Real.log ((b.lo i : ℝ) - 1 / 2) / Real.log N - δ) (la.map (itemExp N P)).sum
      (lb.map (itemExp N P)).sum (lc.map (itemExp N P)).sum)
    (r₁ r₂ r₃ r₄ : ℕ) :
    |dpiece N b i (grp N P la) (grp N P lb) (grp N P lc) r₁ r₂ r₃ r₄| ≤
      (P.cells.length.factorial : ℝ) ^ 3 * (k.factorial : ℝ) *
        (|C| * 2 ^ A' * ((N : ℝ) / Real.log N ^ A')) := by
  set G : ℝ := (P.cells.length.factorial : ℝ) with hGdef
  set KF : ℝ := (k.factorial : ℝ) with hKF
  have hG : 0 < G := by positivity
  have hKF0 : 0 < KF := by positivity
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hRHS : 0 ≤ G ^ 3 * KF * (|C| * 2 ^ A' * ((N : ℝ) / Real.log N ^ A')) := by
    have : 0 ≤ Real.log N := Real.log_nonneg hN1.le
    positivity
  by_cases hT : dpiece N b i (grp N P la) (grp N P lb) (grp N P lc) r₁ r₂ r₃ r₄ = 0
  · rw [hT, abs_zero]; exact hRHS
  -- witnesses
  obtain ⟨q₁, hq₁, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hT
  obtain ⟨q₂, hq₂, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  obtain ⟨q₃, hq₃, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  obtain ⟨m, hm, h4⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
  have hA : grp N P la q₁ ≠ 0 := fun h => h4 (by rw [h]; ring)
  have hB : grp N P lb q₂ ≠ 0 := fun h => h4 (by rw [h]; ring)
  have hC : grp N P lc q₃ ≠ 0 := fun h => h4 (by rw [h]; ring)
  have hcnt : restCnt b i m ≠ 0 := fun h => h4 (by rw [h]; ring)
  obtain ⟨sa1, sa2, sa3⟩ := grp_supp hN2 hP la hA
  obtain ⟨sb1, sb2, sb3⟩ := grp_supp hN2 hP lb hB
  obtain ⟨sc1, sc2, sc3⟩ := grp_supp hN2 hP lc hC
  rw [mem_dy] at hq₁ hq₂ hq₃ hm
  -- the box witness
  obtain ⟨p', hp', hpm⟩ := restCnt_ne_zero hcnt
  obtain ⟨ht, htprod⟩ := b.update_mem i hn₀ hp'
  set t := Function.update p' i n₀
  have hn₀s : b.lo i ≤ n₀ ∧ n₀ < b.hi i ∧ n₀.Prime := by
    simpa [Box.slot, Finset.mem_filter, Finset.mem_Ico, and_assoc] using hn₀
  set lo := b.lo i
  set hi := b.hi i
  set U : ℝ := (lo : ℝ) - 1 / 2 with hUdef
  set M : ℝ := (2 : ℝ) ^ r₄ / 2 with hMdef
  have hhi2 : hi ≤ 2 * lo + 1 := by
    have := (hPv i).2.2; have := (hPv i).2.1
    exact_mod_cast (show (hi : ℝ) ≤ 2 * lo + 1 by linarith)
  have hn₀2 : n₀ ≤ 2 * lo - 1 := by
    have : n₀ ≠ 2 * lo := by
      rintro rfl; exact Nat.not_prime_mul (by omega) (by omega) hn₀s.2.2
    omega
  have hU1 : 1 ≤ U := by
    have : (2 : ℝ) ≤ lo := by exact_mod_cast hlo2
    linarith
  have hUn : U < n₀ := by
    have : (lo : ℝ) ≤ n₀ := by exact_mod_cast hn₀s.1
    linarith
  have hn₀U : (n₀ : ℝ) ≤ 2 * U := by
    have : (n₀ : ℝ) ≤ ((2 * lo - 1 : ℕ) : ℝ) := by exact_mod_cast hn₀2
    rw [Nat.cast_sub (by omega)] at this; push_cast at this; linarith
  have hUhi : U ≤ (N : ℝ) ^ (1 / 3 + δ / 4) := by
    have : (n₀ : ℝ) < hi := by exact_mod_cast hn₀s.2.1
    linarith
  have hM0 : 0 < M := by positivity
  have hnm : ((n₀ * m : ℕ) : ℝ) < N := by
    have := hlt t ht; rw [htprod, hpm] at this; exact_mod_cast this
  have hPt : (N : ℝ) / Real.log N ^ B ≤ (n₀ : ℝ) * m := by
    refine hprod.trans ?_
    have : ∏ j, Pv j ≤ ∏ j, (t j : ℝ) := Finset.prod_le_prod
      (fun j _ => (Real.rpow_nonneg hN0.le _).trans (hPv j).1)
      fun j _ => (hPv j).2.1.trans (by exact_mod_cast (b.mem_tuples ht j).1)
    refine this.trans (le_of_eq ?_)
    rw [← hpm, ← Nat.cast_mul, ← htprod]; push_cast; rfl
  set x : ℝ := U * M with hxdef
  have hLB0 : 0 < 4 * Real.log N ^ B := by
    have : 0 < Real.log N := Real.log_pos hN1
    positivity
  have hx4 : (N : ℝ) / (4 * Real.log N ^ B) ≤ x := by
    have hm2 : (m : ℝ) ≤ 2 * M := by rw [hMdef]; linarith [hm.2]
    have : (n₀ : ℝ) * m ≤ 4 * x := by
      rw [hxdef]
      calc (n₀ : ℝ) * m ≤ (2 * U) * (2 * M) :=
            mul_le_mul hn₀U hm2 (Nat.cast_nonneg _) (by linarith)
        _ = 4 * (U * M) := by ring
    have hLp : 0 < Real.log N ^ B := by have : 0 < Real.log N := Real.log_pos hN1; positivity
    rw [div_le_iff₀ hLB0]
    rw [div_le_iff₀ hLp] at hPt
    calc (N : ℝ) ≤ (n₀ : ℝ) * m * Real.log N ^ B := hPt
      _ ≤ 4 * x * Real.log N ^ B := mul_le_mul_of_nonneg_right this hLp.le
      _ = x * (4 * Real.log N ^ B) := by ring
  have hxN : x < N := by
    have : x < (n₀ : ℝ) * m := by
      rw [hxdef]; exact mul_lt_mul'' hUn hm.1 (by linarith) hM0.le
    push_cast at hnm; linarith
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
        _ ≤ _ := by rw [mul_one]; exact hUhi
    have h' : (N : ℝ) / (4 * Real.log N ^ B) ≥ (N : ℝ) ^ (1 / 3 + δ / 4) := by
      rw [ge_iff_le, le_div_iff₀ hLB0]; linarith
    linarith
  -- scales
  set u : ℝ := Real.log U / Real.log N
  have hUu : U = (N : ℝ) ^ u := (rpow_logDivR hN1 (by linarith)).symm
  have hQpos : ∀ r : ℕ, (0 : ℝ) < 2 ^ r / 2 := fun r => by positivity
  have hscale := prop52Scales_of_bounds (aZ := (N : ℤ)) hδ hδ1 hε hεδ hN1 hUu hfb
    (hQpos r₁) (hQpos r₂) (hQpos r₃) (hq₁.1.trans_le sa2) (hq₂.1.trans_le sb2)
    (hq₃.1.trans_le sc2) hxN.le hxlo (by simp)
  -- normalized identity
  have e := piece_eq_prop52Sum hlo2 hhi2 N (grp N P la) (grp N P lb) (grp N P lc)
    (restCnt b i) hG.ne' hKF0.ne' ((2 : ℝ) ^ r₁ / 2) ((2 : ℝ) ^ r₂ / 2) ((2 : ℝ) ^ r₃ / 2) M
  have hsub := items_subperm hperm
  have hbound := hH x (hX.trans hxhalf) U M ((2 : ℝ) ^ r₁ / 2) ((2 : ℝ) ^ r₂ / 2) ((2 : ℝ) ^ r₃ / 2) hU1 hM1
    (half_le_pow r₁) (half_le_pow r₂) (half_le_pow r₃)
    (by rw [one_mul]) (by rw [one_mul]) (N : ℤ) (by exact_mod_cast (show N ≠ 0 by omega))
    (by simpa using lt_rpow_of_lower hε hε1 hN1 hxlo) hscale
    (slotAlpha lo hi) (fun m => ((restCnt b i m / KF : ℝ) : ℂ))
    (fun q => ((grp N P la q / G : ℝ) : ℂ)) (fun q => ((grp N P lb q / G : ℝ) : ℂ))
    (fun q => ((grp N P lc q / G : ℝ) : ℂ))
    (slotAlpha_norm_le lo hi)
    (fun m => norm_ofReal_div_le hKF0 (by
      rw [abs_of_nonneg (restCnt_nonneg _ _ _)]; exact restCnt_le _ _ _))
    (fun q => norm_ofReal_div_le hG (grp_abs_le hP hsub.1 q))
    (fun q => norm_ofReal_div_le hG (grp_abs_le hP hsub.2.1 q))
    (fun q => norm_ofReal_div_le hG (grp_abs_le hP hsub.2.2 q))
    (fun n hn => by
      unfold slotAlpha at hn
      split_ifs at hn with hc
      · intro p hp hpn
        have hpe : p = n := (Nat.prime_dvd_prime_iff_eq hp hc.1).mp hpn
        subst hpe
        have h1 := hz x hxhalf hxN.le
        have h2 : (N : ℝ) ^ κ ≤ lo := (hPv i).1.trans (hPv i).2.1
        have h3 : (lo : ℝ) ≤ p := by exact_mod_cast hc.2.1
        linarith
      · exact absurd rfl hn)
    (hSW lo hi hlo2)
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
  -- conclude
  have hnorm : |dpiece N b i (grp N P la) (grp N P lb) (grp N P lc) r₁ r₂ r₃ r₄| =
      G ^ 3 * KF * ‖prop52Sum (slotAlpha lo hi) (fun m => ((restCnt b i m / KF : ℝ) : ℂ))
        (fun q => ((grp N P la q / G : ℝ) : ℂ)) (fun q => ((grp N P lb q / G : ℝ) : ℂ))
        (fun q => ((grp N P lc q / G : ℝ) : ℂ)) U M ((2 : ℝ) ^ r₁ / 2) ((2 : ℝ) ^ r₂ / 2)
        ((2 : ℝ) ^ r₃ / 2) (N : ℤ)‖ := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    unfold dpiece dy
    simp only [Box.slot] at e ⊢
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hnorm]
  exact mul_le_mul_of_nonneg_left (hbound.trans hlog) (by positivity)


end Goldbach1745928.V7.Transfer
