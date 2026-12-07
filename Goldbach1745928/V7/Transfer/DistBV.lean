import Goldbach1745928.V7.Transfer.DistDefs
import Goldbach1745928.BelowHalfDistribution

/-!
# V7 §3.9: below-half terms on the original prime sequence (Bombieri–Vinogradov)

Proof of `distOK_bv'` (the statement of `distOK_bv`): on a rank-one box the
discrepancy of a coefficient supported on `d ≤ N^{1/2-δ}`, `(d,N) = 1`, is exactly
a weighted sum of `BelowHalfDistribution.discrepancy` (interval prime counts with
the total count as main term), bounded by `signed_window_below_half`.
-/

open Finset Filter
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open MathlibNt.SieveTheory.BombieriVinogradov

/-- The primes of a rank-one box. -/
noncomputable def Box.primes1 (b : Box 1) : Finset ℕ :=
  (Ico (b.lo 0) (b.hi 0)).filter Nat.Prime

theorem Box.sum_tuples_one (b : Box 1) (g : ℕ → ℝ) :
    ∑ p ∈ b.tuples, g (∏ j, p j) = ∑ q ∈ b.primes1, g q := by
  refine Finset.sum_nbij' (fun p => p 0) (fun q => fun _ => q) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Box.tuples, Fintype.mem_piFinset] at hp
    simpa [Box.primes1] using hp 0
  · intro q hq
    simp only [Box.tuples, Fintype.mem_piFinset]
    intro i
    rw [Subsingleton.elim i 0]
    simpa [Box.primes1] using hq
  · intro p _
    funext i
    rw [Subsingleton.elim i 0]
  · intro q _; rfl
  · intro p _; simp

theorem Box.card_one (b : Box 1) : b.card = (b.primes1.card : ℝ) := by
  have := b.sum_tuples_one (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact this

/-- Interval counts as differences of prefix counts. -/
theorem card_filter_Ico_eq_sub (lo hi : ℕ) (h : lo ≤ hi) (P : ℕ → Prop) [DecidablePred P] :
    (((Ico (lo + 1) (hi + 1)).filter P).card : ℝ) =
      (((range (hi + 1)).filter P).card : ℝ) - (((range (lo + 1)).filter P).card : ℝ) := by
  have hu : range (hi + 1) = Ico 0 (lo + 1) ∪ Ico (lo + 1) (hi + 1) := by
    rw [Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]
  rw [hu, Finset.filter_union, Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 (lo + 1) (hi + 1))),
    Finset.range_eq_Ico]
  push_cast; ring

/-- `∑_{d ∣ n} ρ(d)` as a sum over `d ≤ Q`, for `ρ` supported on `[1, Q]`. -/
theorem divSum_eq_Icc {Q n : ℕ} (hn : n ≠ 0) {ρ : ℕ → ℝ}
    (hsupp : ∀ d, ρ d ≠ 0 → 1 ≤ d ∧ d ≤ Q) :
    divSum ρ n = ∑ d ∈ Icc 1 Q, if d ∣ n then ρ d else 0 := by
  rw [← Finset.sum_filter, divSum]
  symm
  refine Finset.sum_subset (fun d hd => ?_) (fun d hd hd' => ?_)
  · simp only [Finset.mem_filter] at hd
    exact Nat.mem_divisors.mpr ⟨hd.2, hn⟩
  · by_contra h
    obtain ⟨h1, h2⟩ := hsupp d h
    exact hd' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, (Nat.mem_divisors.mp hd).1⟩)

/-- The rank-one discrepancy as a weighted sum of residue-class discrepancies. -/
theorem disc_one_eq {N Q : ℕ} (b : Box 1) {ρ : ℕ → ℝ}
    (hsupp : ∀ d, ρ d ≠ 0 → 1 ≤ d ∧ d ≤ Q) (hlt : ∀ q ∈ b.primes1, q < N) :
    disc N Q b ρ = ∑ d ∈ Icc 1 Q, ρ d *
      ((((b.primes1).filter fun q => q ≡ N [MOD d]).card : ℝ) -
        (b.primes1.card : ℝ) / (d.totient : ℝ)) := by
  have hbs : boxSieveSum N b ρ = ∑ q ∈ b.primes1, divSum ρ (N - q) :=
    b.sum_tuples_one (fun n => divSum ρ (N - n))
  have h1 : ∑ q ∈ b.primes1, divSum ρ (N - q) =
      ∑ d ∈ Icc 1 Q, ρ d * (((b.primes1).filter fun q => q ≡ N [MOD d]).card : ℝ) := by
    rw [Finset.sum_congr rfl fun q hq => divSum_eq_Icc (by have := hlt q hq; omega) hsupp,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hiff : d ∣ N - q ↔ q ≡ N [MOD d] := (Nat.modEq_iff_dvd' (hlt q hq).le).symm
    by_cases h : q ≡ N [MOD d]
    · rw [if_pos (hiff.mpr h), if_pos h]; simp
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]; simp
  unfold disc meanDensity
  rw [hbs, h1, b.card_one, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Lower endpoint of a rank-one box in the `(lo', hi']` convention, clipped at `N`. -/
def Box.loC (N : ℕ) (b : Box 1) : ℕ := min (b.lo 0 - 1) N
/-- Upper endpoint of a rank-one box in the `(lo', hi']` convention, clipped at `N`. -/
def Box.hiC (N : ℕ) (b : Box 1) : ℕ := max (b.loC N) (min (b.hi 0 - 1) N)

theorem Box.loC_le_hiC (N : ℕ) (b : Box 1) : b.loC N ≤ b.hiC N := le_max_left _ _
theorem Box.hiC_le (N : ℕ) (b : Box 1) : b.hiC N ≤ N :=
  max_le (min_le_right _ _) (min_le_right _ _)
theorem Box.loC_le (N : ℕ) (b : Box 1) : b.loC N ≤ N := min_le_right _ _

theorem Box.primes1_eq {N : ℕ} (b : Box 1) (hNp : ¬ N.Prime)
    (hlt : ∀ q ∈ b.primes1, q < N) :
    b.primes1 = (Ico (b.loC N + 1) (b.hiC N + 1)).filter Nat.Prime := by
  ext q
  simp only [Box.primes1, Box.hiC, Box.loC, Finset.mem_filter, Finset.mem_Ico]
  constructor
  · rintro ⟨⟨h1, h2⟩, hq⟩
    have := hlt q (by simp [Box.primes1, h1, h2, hq])
    have := hq.two_le
    refine ⟨⟨by omega, by omega⟩, hq⟩
  · rintro ⟨⟨h1, h2⟩, hq⟩
    have := hq.two_le
    have hqN : q ≠ N := fun h => hNp (h ▸ hq)
    refine ⟨⟨by omega, by omega⟩, hq⟩

open MathlibNt.SieveTheory.BombieriVinogradov in
theorem disc_one_eq_discrepancy {N Q : ℕ} (b : Box 1) {ρ : ℕ → ℝ} (hNp : ¬ N.Prime)
    (hsupp : ∀ d, ρ d ≠ 0 → 1 ≤ d ∧ d ≤ Q) (hlt : ∀ q ∈ b.primes1, q < N) :
    disc N Q b ρ = ∑ d ∈ Icc 1 Q, ρ d *
      BelowHalfDistribution.discrepancy (b.loC N) (b.hiC N) d (N % d) := by
  rw [disc_one_eq b hsupp hlt, b.primes1_eq hNp hlt]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  have hle := b.loC_le_hiC N
  unfold BelowHalfDistribution.discrepancy primesInAP
  have e1 := card_filter_Ico_eq_sub _ _ hle (fun p => p.Prime ∧ p ≡ N % d [MOD d])
  have e2 := card_filter_Ico_eq_sub _ _ hle (fun p => p.Prime ∧ p ≡ 0 [MOD 1])
  rw [← e1, ← e2, Finset.filter_filter]
  have f1 : (Ico (b.loC N + 1) (b.hiC N + 1)).filter (fun p => p.Prime ∧ p ≡ N [MOD d]) =
      (Ico (b.loC N + 1) (b.hiC N + 1)).filter (fun p => p.Prime ∧ p ≡ N % d [MOD d]) :=
    Finset.filter_congr fun q _ => and_congr Iff.rfl
      ⟨fun h => h.trans (Nat.mod_modEq N d).symm, fun h => h.trans (Nat.mod_modEq N d)⟩
  have f2 : (Ico (b.loC N + 1) (b.hiC N + 1)).filter Nat.Prime =
      (Ico (b.loC N + 1) (b.hiC N + 1)).filter (fun p => p.Prime ∧ p ≡ 0 [MOD 1]) :=
    Finset.filter_congr fun q _ => by simp [Nat.modEq_one]
  rw [f1, f2]

theorem Box.primes1_lt {κ B : ℝ} {N : ℕ} {b : Box 1} (hb : b.Admissible κ B N) :
    ∀ q ∈ b.primes1, q < N := by
  intro q hq
  obtain ⟨_, _, _, _, _, hlt⟩ := hb
  have hmem : (fun _ : Fin 1 => q) ∈ b.tuples := by
    simp only [Box.tuples, Fintype.mem_piFinset]
    intro i
    rw [Subsingleton.elim i 0]
    simpa [Box.primes1] using hq
  simpa using hlt _ hmem

theorem mod_mem_unitResidues {N d : ℕ} (hd : 1 ≤ d) (hc : d.Coprime N) :
    N % d ∈ AnalyticNumberTheory.Sieve.unitResidues d := by
  simp only [AnalyticNumberTheory.Sieve.unitResidues, Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  unfold Nat.Coprime
  rw [← Nat.gcd_rec]
  exact hc

/-- One rank-one box: the BV bound for a bounded below-half coefficient. -/
theorem abs_disc_one_le {N Q : ℕ} {ε M A C0 : ℝ} (b : Box 1) {ρ : ℕ → ℝ}
    (hNp : ¬ N.Prime) (hlt : ∀ q ∈ b.primes1, q < N)
    (hb : ∀ d, |ρ d| ≤ M)
    (hs : ∀ d, ρ d ≠ 0 → 1 ≤ d ∧ d ≤ Q ∧ d ≤ MathlibNt.SieveTheory.LiuWeight.liuSourceDEpsilon N ε ∧ d.Coprime N)
    (hBV : ∀ (S : Finset ℕ), S ⊆ Icc 1 (MathlibNt.SieveTheory.LiuWeight.liuSourceDEpsilon N ε) →
      ∀ (w : ℕ → ℝ) (a : ℕ → ℕ), (∀ q ∈ S, |w q| ≤ 1) →
        (∀ q ∈ S, a q ∈ AnalyticNumberTheory.Sieve.unitResidues q) →
        |∑ q ∈ S, w q * BelowHalfDistribution.discrepancy (b.loC N) (b.hiC N) q (a q)| ≤
          C0 * (N : ℝ) / Real.log N ^ A) :
    |disc N Q b ρ| ≤ (|M| + 1) * (C0 * (N : ℝ) / Real.log N ^ A) := by
  have hM1 : 0 < |M| + 1 := by positivity
  rw [disc_one_eq_discrepancy b hNp (fun d hd => ⟨(hs d hd).1, (hs d hd).2.1⟩) hlt]
  set S := (Icc 1 Q).filter fun d => ρ d ≠ 0
  have hsum : ∑ d ∈ Icc 1 Q, ρ d * BelowHalfDistribution.discrepancy (b.loC N) (b.hiC N) d (N % d) =
      (|M| + 1) * ∑ d ∈ S, (ρ d / (|M| + 1)) *
        BelowHalfDistribution.discrepancy (b.loC N) (b.hiC N) d (N % d) := by
    rw [Finset.mul_sum, Finset.sum_filter_of_ne (fun d _ h => by
      intro h0; apply h; rw [h0]; simp)]
    refine Finset.sum_congr rfl fun d _ => ?_
    field_simp
  rw [hsum, abs_mul, abs_of_pos hM1]
  refine mul_le_mul_of_nonneg_left (hBV S (fun d hd => ?_) _ _ (fun d _ => ?_) (fun d hd => ?_))
    hM1.le
  · obtain ⟨_, hd⟩ := Finset.mem_filter.mp hd
    obtain ⟨h1, _, h3, _⟩ := hs d hd
    exact Finset.mem_Icc.mpr ⟨h1, h3⟩
  · rw [abs_div, abs_of_pos hM1, div_le_one hM1]
    linarith [hb d, le_abs_self M]
  · obtain ⟨_, hd⟩ := Finset.mem_filter.mp hd
    obtain ⟨h1, _, _, h4⟩ := hs d hd
    exact mod_mem_unitResidues h1 h4

/-- Polylog families of boxes: `(log N)^C · K N / (log N)^{|C|+3} ≤ η H_N` once
`K ≤ η · c_univ · log N`. -/
theorem polylog_absorb {N : ℕ} {C K η len : ℝ} (hN : 2 ≤ N) (hL : 1 ≤ Real.log N)
    (hlen : len ≤ Real.log N ^ C) (_hlen0 : 0 ≤ len) (hK0 : 0 ≤ K)
    (hK : K ≤ η * universalFactor * Real.log N) :
    len * (K * (N : ℝ) / Real.log N ^ (|C| + 3)) ≤ η * H N := by
  set L := Real.log N with hLdef
  have hL0 : 0 < L := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpow : L ^ (|C| + 3) = L ^ |C| * L ^ 3 := by
    rw [Real.rpow_add hL0]; norm_cast
  have hLC : L ^ C ≤ L ^ |C| := Real.rpow_le_rpow_of_exponent_le hL (le_abs_self C)
  have hLCpos : 0 < L ^ |C| := Real.rpow_pos_of_pos hL0 _
  have hb : K * (N : ℝ) / L ^ (|C| + 3) ≥ 0 := by positivity
  calc len * (K * (N : ℝ) / L ^ (|C| + 3))
      ≤ L ^ |C| * (K * (N : ℝ) / L ^ (|C| + 3)) :=
        mul_le_mul_of_nonneg_right (hlen.trans hLC) hb
    _ = K * N / L ^ 3 := by rw [hpow]; field_simp
    _ ≤ η * universalFactor * L * N / L ^ 3 := by gcongr
    _ = η * (universalFactor * N / L ^ 2) := by field_simp
    _ ≤ η * H N := by
        have hη : 0 ≤ η := by
          by_contra h; push Not at h
          have : η * universalFactor * L < 0 :=
            mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h universalFactor_pos) hL0
          linarith
        refine mul_le_mul_of_nonneg_left ?_ hη
        unfold H
        gcongr
        exact universalFactor_le_singularFactor N

/-- **Below-half part** of the distribution side (statement of `distOK_bv`). -/
theorem distOK_bv' {κ B C η δ M : ℝ} (_hκ : 0 < κ) (_hB : 0 < B) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (ρ : ℕ → ℝ), (∀ d, |ρ d| ≤ M) →
      (∀ d, ρ d ≠ 0 → 1 ≤ d ∧ d ≤ Q ∧ (d : ℝ) ≤ (N : ℝ) ^ (1 / 2 - δ) ∧ d.Coprime N) →
      ∀ bs : List (Box 1), (bs.length : ℝ) ≤ Real.log N ^ C →
        (∀ b ∈ bs, b.Admissible κ B N) →
        (bs.map fun b => |disc N Q b ρ|).sum ≤ η * H N := by
  set ε := min δ (1 / 4) with hεdef
  have hε0 : 0 < ε := lt_min hδ (by norm_num)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε4 : ε < 1 / 2 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨C0, hC0, hev⟩ := BelowHalfDistribution.signed_window_below_half (A := |C| + 3)
    hε0 hε4 (by positivity)
  have hlogtend := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hK : ∀ᶠ N : ℕ in atTop,
      (|M| + 1) * C0 ≤ η * universalFactor * Real.log N ∧ 1 ≤ Real.log N := by
    have hc : 0 < η * universalFactor := mul_pos hη universalFactor_pos
    refine (hlogtend.eventually_ge_atTop ((|M| + 1) * C0 / (η * universalFactor))).and
      (hlogtend.eventually_ge_atTop 1) |>.mono fun N ⟨h1, h2⟩ => ⟨?_, by simpa using h2⟩
    rw [div_le_iff₀ hc] at h1; simp only [Function.comp] at h1; linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((hev.and hK).and (eventually_ge_atTop 4))
  refine ⟨N₀, fun N hN hevN Q ρ hb hs bs hlen hadm => ?_⟩
  obtain ⟨⟨hBV, hKN, hL⟩, hN4⟩ := hN₀ N hN
  have hNp : ¬ N.Prime := fun hp => by
    have := (hp.even_iff).mp hevN; omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hs' : ∀ d, ρ d ≠ 0 → 1 ≤ d ∧ d ≤ Q ∧
      d ≤ MathlibNt.SieveTheory.LiuWeight.liuSourceDEpsilon N ε ∧ d.Coprime N := by
    intro d hd
    obtain ⟨h1, h2, h3, h4⟩ := hs d hd
    refine ⟨h1, h2, ?_, h4⟩
    unfold MathlibNt.SieveTheory.LiuWeight.liuSourceDEpsilon
    exact Nat.le_floor (h3.trans (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)))
  have hbox : ∀ b ∈ bs, |disc N Q b ρ| ≤ (|M| + 1) * (C0 * (N : ℝ) / Real.log N ^ (|C| + 3)) :=
    fun b hbm => abs_disc_one_le b hNp (Box.primes1_lt (hadm b hbm)) hb hs'
      (fun S hS w a hw ha => hBV (b.loC N) (b.hiC N) (b.loC_le N) (b.hiC_le N) S hS w a hw ha)
  refine (list_sum_le_card_mul bs _ hbox).trans ?_
  have e : (bs.length : ℝ) * ((|M| + 1) * (C0 * (N : ℝ) / Real.log N ^ (|C| + 3))) =
      (bs.length : ℝ) * ((|M| + 1) * C0 * (N : ℝ) / Real.log N ^ (|C| + 3)) := by ring
  rw [e]
  exact polylog_absorb (by omega) hL hlen (Nat.cast_nonneg _) (by positivity) hKN

end Goldbach1745928.V7.Transfer
