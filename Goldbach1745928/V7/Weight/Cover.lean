import Goldbach1745928.V7.Weight.TransferDraft
import Goldbach1745928.V7.Transfer.Statement
import MathlibNt.SieveTheory.LiLiuPrereqBuchstabPNT

/-!
# Rank-one dyadic cover of the original prime sequence

The marked count of `TransferDraft` (`p` over `primeInputs N`) is compared with the box
sums of `Transfer.markedSifted` over the dyadic rank-one boxes
`[N/2^{j+1}, N/2^j)`, `j < J(N)`, `2^{J(N)} ≈ (log N)^3`:
* primes below `N/2^{J(N)}` cost `≤ K N/(log N)^3 = o(H_N)` (`K` bounds the marks per `p`);
* primes `p ∣ N` cost `≤ K log N/log 2 = o(H_N)`;
* `∑ X_b C(N)/log N = ρ_N H_N` with `ρ_N → 1` by the prime number theorem.
-/

namespace Goldbach1745928.V7.Weight

open Finset Filter Transfer
open scoped Classical

/-- The number of marks attached to the input `p`. -/
noncomputable def markCnt (N r : ℕ) (D : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ) (p : ℕ) : ℕ :=
  ((markTuples N r D).filter fun ℓ =>
    (∏ i, ℓ i) ∣ N - p ∧
      Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ z (expo N ℓ)) (N - p)).card

theorem markedCount_eq (N r : ℕ) (D : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ) :
    markedCount N r D z = ∑ p ∈ primeInputs N, markCnt N r D z p := rfl

/-- The dyadic rank-one box `[N/2^{j+1}, N/2^j)`. -/
def dyBox (N j : ℕ) : Box 1 := ⟨fun _ => N / 2 ^ (j + 1), fun _ => N / 2 ^ j⟩

/-- The primes of `[a, b)`. -/
def primesIco (a b : ℕ) : Finset ℕ := (Ico a b).filter Nat.Prime

theorem piFinset_fin_one (S : Finset ℕ) :
    Fintype.piFinset (fun _ : Fin 1 => S) =
      S.map ⟨fun x _ => x, fun _ _ h => congrFun h 0⟩ := by
  ext p
  simp only [Fintype.mem_piFinset, Finset.mem_map]
  constructor
  · intro h
    exact ⟨p 0, h 0, funext fun i => by rw [Subsingleton.elim i 0]; rfl⟩
  · rintro ⟨x, hx, rfl⟩ _
    exact hx

theorem dyBox_tuples (N j : ℕ) :
    (dyBox N j).tuples = (primesIco (N / 2 ^ (j + 1)) (N / 2 ^ j)).map
      ⟨fun x _ => x, fun _ _ h => congrFun h 0⟩ :=
  piFinset_fin_one _

theorem dyBox_card (N j : ℕ) :
    (dyBox N j).card = ((primesIco (N / 2 ^ (j + 1)) (N / 2 ^ j)).card : ℝ) := by
  unfold Box.card
  rw [dyBox_tuples, card_map]

theorem markedSifted_dyBox (N j r : ℕ) (D : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ) :
    markedSifted N (dyBox N j) D z =
      ∑ p ∈ primesIco (N / 2 ^ (j + 1)) (N / 2 ^ j), (markCnt N r D z p : ℝ) := by
  unfold markedSifted
  rw [Finset.sum_comm, dyBox_tuples, sum_map]
  refine sum_congr rfl fun p _ => ?_
  simp only [Fin.prod_univ_one]
  rw [Finset.sum_boole]
  rfl

/-- Telescoping of the dyadic sums. -/
theorem dyadic_telescope (N : ℕ) (g : ℕ → ℝ) : ∀ J : ℕ,
    ((List.range J).map fun j => ∑ p ∈ Ico (N / 2 ^ (j + 1)) (N / 2 ^ j), g p).sum =
      ∑ p ∈ Ico (N / 2 ^ J) N, g p
  | 0 => by simp
  | J + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, dyadic_telescope N g J]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [add_comm, Finset.sum_Ico_consecutive]
    · exact Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J))
        (by positivity)
    · exact Nat.div_le_self _ _

/-! ## Bound on the number of marks per input -/

theorem card_bigPrimeFactors_le {N m : ℕ} {h : ℝ} (hh : 0 < h) (hN : 2 ≤ N) (hm0 : m ≠ 0)
    (hm : m < N) :
    (m.primeFactors.filter fun q : ℕ => (N : ℝ) ^ h ≤ (q : ℝ)).card ≤ ⌊1 / h⌋₊ := by
  set S := m.primeFactors.filter fun q : ℕ => (N : ℝ) ^ h ≤ (q : ℝ)
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hprod : ((∏ q ∈ S, q : ℕ) : ℝ) ≤ m := by
    have hd : (∏ q ∈ S, q) ∣ m :=
      (Finset.prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans
        (Nat.prod_primeFactors_dvd m)
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd
  have hpow : ((N : ℝ) ^ h) ^ S.card ≤ ∏ q ∈ S, (q : ℝ) := by
    rw [← prod_const]
    exact Finset.prod_le_prod (fun _ _ => by positivity) fun q hq => (mem_filter.mp hq).2
  rw [← Nat.cast_prod] at hpow
  have hlt : (N : ℝ) ^ (h * S.card) < (N : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_mul_natCast (by positivity), Real.rpow_one]
    have : (m : ℝ) < N := by exact_mod_cast hm
    linarith
  have h1 : h * S.card < 1 := (Real.rpow_lt_rpow_left_iff hN1).mp hlt
  apply Nat.le_floor
  rw [le_div_iff₀ hh]
  linarith

theorem markCnt_le {N r : ℕ} {D : Set (Fin r → ℝ)} {z : (Fin r → ℝ) → ℝ} {h : ℝ}
    (hh : 0 < h) (hN : 2 ≤ N) (hD : ∀ t ∈ D, ∀ i, h ≤ t i) {p : ℕ} (hp0 : 0 < p) (hp : p < N) :
    markCnt N r D z p ≤ ⌊1 / h⌋₊ ^ r := by
  set S := (N - p).primeFactors.filter fun q : ℕ => (N : ℝ) ^ h ≤ (q : ℝ)
  have hm0 : N - p ≠ 0 := by omega
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsub : ((markTuples N r D).filter fun ℓ =>
      (∏ i, ℓ i) ∣ N - p ∧
        Buchstab.survives (allowedPrimes N) ((N : ℝ) ^ z (expo N ℓ)) (N - p)) ⊆
      Fintype.piFinset fun _ => S := by
    intro ℓ hℓ
    rw [mem_filter] at hℓ
    obtain ⟨hmem, hdvd, -⟩ := hℓ
    unfold markTuples at hmem
    rw [mem_filter, Fintype.mem_piFinset] at hmem
    obtain ⟨hall, -, hD'⟩ := hmem
    rw [Fintype.mem_piFinset]
    intro i
    have hpr : (ℓ i).Prime := (mem_filter.mp (hall i)).2.1
    have hdi : ℓ i ∣ N - p := (Finset.dvd_prod_of_mem ℓ (mem_univ i)).trans hdvd
    refine mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hdi, hm0⟩, ?_⟩
    have he := hD _ hD' i
    unfold expo at he
    rw [le_div_iff₀ hlogN] at he
    have hl0 : (0 : ℝ) < ℓ i := by exact_mod_cast hpr.pos
    rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    calc Real.exp (h * Real.log N) ≤ Real.exp (Real.log (ℓ i)) := Real.exp_le_exp.mpr he
      _ = ℓ i := Real.exp_log hl0
  refine (card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
  exact Nat.pow_le_pow_left (card_bigPrimeFactors_le hh hN hm0 (by omega)) r

/-! ## The dyadic family -/

/-- `L(N) = ⌊log N⌋^3`. -/
noncomputable def Lc (N : ℕ) : ℕ := ⌊Real.log N⌋₊ ^ 3

/-- Number of dyadic boxes: `2^J ≤ L(N) < 2^{J+1}`. -/
noncomputable def Jc (N : ℕ) : ℕ := Nat.log 2 (Lc N)

/-- Lower end of the cover. -/
noncomputable def loN (N : ℕ) : ℕ := N / 2 ^ Jc N

noncomputable def boxes (N : ℕ) : List (Box 1) := (List.range (Jc N)).map (dyBox N)

theorem Lc_pos {N : ℕ} (hx : 2 ≤ Real.log N) : 0 < Lc N := by
  unfold Lc
  have : 1 ≤ ⌊Real.log N⌋₊ := Nat.le_floor (by norm_num; linarith)
  positivity

theorem Lc_le {N : ℕ} (hx : 2 ≤ Real.log N) : (Lc N : ℝ) ≤ Real.log N ^ 3 := by
  unfold Lc
  push_cast
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (by linarith)) 3

theorem Lc_ge {N : ℕ} (hx : 2 ≤ Real.log N) : Real.log N ^ 3 / 8 ≤ (Lc N : ℝ) := by
  unfold Lc
  push_cast
  have h1 : Real.log N / 2 ≤ (⌊Real.log N⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log N)
    linarith
  have := pow_le_pow_left₀ (by linarith) h1 3
  calc Real.log N ^ 3 / 8 = (Real.log N / 2) ^ 3 := by ring
    _ ≤ _ := this

theorem two_pow_Jc_le {N : ℕ} (hx : 2 ≤ Real.log N) : ((2 ^ Jc N : ℕ) : ℝ) ≤ Lc N := by
  exact_mod_cast Nat.pow_log_le_self 2 (Lc_pos hx).ne'

theorem lt_two_pow_Jc {N : ℕ} : (Lc N : ℝ) < 2 * ((2 ^ Jc N : ℕ) : ℝ) := by
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (Lc N)
  rw [pow_succ] at this
  have h : (Lc N : ℝ) < ((2 ^ Nat.log 2 (Lc N) * 2 : ℕ) : ℝ) := by exact_mod_cast this
  unfold Jc; push_cast at h ⊢; linarith

theorem Jc_le {N : ℕ} (hx : 2 ≤ Real.log N) : (Jc N : ℝ) ≤ Real.log N ^ 3 := by
  have h1 : (Jc N : ℝ) < ((2 ^ Jc N : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
  linarith [two_pow_Jc_le hx, Lc_le hx]

theorem loN_le {N : ℕ} (hx : 2 ≤ Real.log N) :
    (loN N : ℝ) ≤ 16 * N / Real.log N ^ 3 := by
  have hpos : (0 : ℝ) < ((2 ^ Jc N : ℕ) : ℝ) := by positivity
  have h1 : (loN N : ℝ) ≤ N / ((2 ^ Jc N : ℕ) : ℝ) := Nat.cast_div_le
  have hl3 : 0 < Real.log N ^ 3 := by positivity
  have h2 : Real.log N ^ 3 / 16 ≤ ((2 ^ Jc N : ℕ) : ℝ) := by
    linarith [Lc_ge hx, lt_two_pow_Jc (N := N)]
  refine h1.trans ?_
  rw [div_le_div_iff₀ hpos hl3]
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith

theorem loN_ge {N : ℕ} (hx : 2 ≤ Real.log N) :
    (N : ℝ) / Real.log N ^ 3 - 1 ≤ loN N := by
  have hpos : (0 : ℝ) < ((2 ^ Jc N : ℕ) : ℝ) := by positivity
  have h1 : (N : ℝ) / ((2 ^ Jc N : ℕ) : ℝ) - 1 ≤ loN N := by
    unfold loN
    have := Nat.lt_div_mul_add (a := N) (b := 2 ^ Jc N) (by positivity)
    have h' : (N : ℝ) < ((N / 2 ^ Jc N : ℕ) : ℝ) * ((2 ^ Jc N : ℕ) : ℝ) + ((2 ^ Jc N : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [div_sub_one hpos.ne', div_le_iff₀ hpos]
    linarith
  have h2 : (N : ℝ) / Real.log N ^ 3 ≤ (N : ℝ) / ((2 ^ Jc N : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos ((two_pow_Jc_le hx).trans (Lc_le hx))
  linarith

theorem loN_le_div {N j : ℕ} (hj : j < Jc N) : loN N ≤ N / 2 ^ (j + 1) :=
  Nat.div_le_div_left (Nat.pow_le_pow_right (by norm_num) hj) (by positivity)

theorem boxes_admissible {N : ℕ} (hx : 2 ≤ Real.log N)
    (hE : (N : ℝ) ^ (1 / 2 : ℝ) ≤ N / Real.log N ^ 3 - 1)
    (hE' : (N : ℝ) / Real.log N ^ 4 ≤ N / Real.log N ^ 3 - 1) :
    ∀ b ∈ boxes N, b.Admissible (1 / 2) 4 N := by
  intro b hb
  unfold boxes at hb
  rw [List.mem_map] at hb
  obtain ⟨j, hj, rfl⟩ := hb
  rw [List.mem_range] at hj
  have hlo : ((loN N : ℕ) : ℝ) ≤ ((N / 2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast loN_le_div hj
  have hge := loN_ge hx
  refine ⟨le_rfl, by norm_num, fun _ => ((N / 2 ^ (j + 1) : ℕ) : ℝ), fun _ => ⟨?_, le_rfl, ?_⟩, ?_, ?_⟩
  · linarith
  · show ((N / 2 ^ j : ℕ) : ℝ) ≤ 2 * ((N / 2 ^ (j + 1) : ℕ) : ℝ) + 1
    have e : N / 2 ^ (j + 1) = N / 2 ^ j / 2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
    have : N / 2 ^ j ≤ 2 * (N / 2 ^ (j + 1)) + 1 := by rw [e]; omega
    exact_mod_cast this
  · rw [Fin.prod_univ_one, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (hE'.trans hge).trans hlo
  · intro p hp
    rw [dyBox_tuples, Finset.mem_map] at hp
    obtain ⟨x, hx', rfl⟩ := hp
    simp only [Fin.prod_univ_one]
    have := (Finset.mem_Ico.mp (mem_filter.mp hx').1).2
    exact lt_of_lt_of_le this (Nat.div_le_self _ _)

theorem boxes_length (N : ℕ) : (boxes N).length = Jc N := by
  simp [boxes]

/-! ## Eventual estimates -/

theorem eventually_real_good : ∀ᶠ x : ℝ in atTop, 2 ≤ Real.log x ∧
    x ^ (1 / 2 : ℝ) ≤ x / Real.log x ^ 3 - 1 ∧ x / Real.log x ^ 4 ≤ x / Real.log x ^ 3 - 1 := by
  have hlo := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound
    (by norm_num : (0 : ℝ) < 1 / 4)
  filter_upwards [hlo, eventually_ge_atTop (Real.exp 2)] with x h1 hx
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos 2) hx
  have ha : 2 ≤ Real.log x := by
    rw [← Real.log_exp 2]; exact Real.log_le_log (Real.exp_pos 2) hx
  set a := Real.log x
  have hs0 : 0 ≤ x ^ (1 / 2 : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg hs0,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  set s := x ^ (1 / 2 : ℝ)
  have hss : s * s = x := by
    rw [← Real.rpow_add hx0]; norm_num
  have hs1 : 1 ≤ s := by
    have : (1 : ℝ) ≤ x := by
      have := Real.add_one_le_exp 2; linarith
    exact Real.one_le_rpow this (by norm_num)
  have ha3 : 0 < a ^ 3 := by positivity
  set q := x / a ^ 3 with hq
  have hqa : q * a ^ 3 = x := by rw [hq]; field_simp
  have hq1 : s + 1 ≤ q := by
    rw [hq, le_div_iff₀ ha3]
    nlinarith
  refine ⟨ha, by linarith, ?_⟩
  have e : x / a ^ 4 = q / a := by rw [hq]; field_simp
  rw [e, div_le_iff₀ (by linarith)]
  nlinarith

theorem eventually_good : ∀ᶠ N : ℕ in atTop, 2 ≤ Real.log N ∧
    (N : ℝ) ^ (1 / 2 : ℝ) ≤ N / Real.log N ^ 3 - 1 ∧
      (N : ℝ) / Real.log N ^ 4 ≤ N / Real.log N ^ 3 - 1 :=
  tendsto_natCast_atTop_atTop.eventually eventually_real_good

theorem tendsto_logpow_div (n : ℕ) :
    Tendsto (fun N : ℕ => Real.log N ^ n / N) atTop (nhds 0) := by
  have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 n one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  simpa [Function.comp_def] using this

theorem tendsto_inv_log :
    Tendsto (fun N : ℕ => 1 / Real.log N) atTop (nhds 0) := by
  have := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa [Function.comp_def] using this

theorem tendsto_primeCounting_ratio :
    Tendsto (fun N : ℕ => (Nat.primeCounting N : ℝ) * Real.log N / N) atTop (nhds 1) := by
  have h := LiLiuPrereqBuchstab.primePi_asymptotic
  rw [Asymptotics.isEquivalent_iff_tendsto_one] at h
  · have := h.comp tendsto_natCast_atTop_atTop
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    simp only [Function.comp_def, Pi.div_apply, LiLiuPrereqBuchstab.primePi, Nat.floor_natCast]
    rw [div_div_eq_mul_div]
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_ne_zero (by linarith) (Real.log_pos hx).ne'

theorem primeCounting_eq_card (N : ℕ) :
    Nat.primeCounting N = ((range (N + 1)).filter Nat.Prime).card := by
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range]

theorem card_primesIco_le (a N : ℕ) : (primesIco a N).card ≤ Nat.primeCounting N := by
  rw [primeCounting_eq_card]
  refine card_le_card fun p hp => ?_
  simp only [primesIco, mem_filter, mem_Ico, mem_range] at hp ⊢
  exact ⟨by omega, hp.2⟩

theorem primeCounting_le_card (a N : ℕ) :
    Nat.primeCounting N ≤ (primesIco a N).card + a + 1 := by
  rw [primeCounting_eq_card]
  have hsub : (range (N + 1)).filter Nat.Prime ⊆ (range a ∪ primesIco a N) ∪ {N} := by
    intro p hp
    simp only [primesIco, mem_filter, mem_Ico, mem_range, mem_union, mem_singleton] at hp ⊢
    by_cases h1 : p < a
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : p = N
      · exact Or.inr h2
      · exact Or.inl (Or.inr ⟨⟨by omega, by omega⟩, hp.2⟩)
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  rw [card_singleton]
  have := card_union_le (range a) (primesIco a N)
  rw [card_range] at this
  omega

/-- `ρ_N = π([N/2^J, N)) log N / N`. -/
noncomputable def rho (N : ℕ) : ℝ := ((primesIco (loN N) N).card : ℝ) * Real.log N / N

theorem tendsto_rho : Tendsto rho atTop (nhds 1) := by
  have hg : Tendsto (fun N : ℕ => (Nat.primeCounting N : ℝ) * Real.log N / N -
      16 * (1 / Real.log N) ^ 2 - Real.log N ^ 1 / N) atTop (nhds 1) := by
    have := (tendsto_primeCounting_ratio.sub ((tendsto_inv_log.pow 2).const_mul 16)).sub
      (tendsto_logpow_div 1)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hg tendsto_primeCounting_ratio ?_ ?_
  · filter_upwards [eventually_good, eventually_ge_atTop 1] with N hN hN1
    obtain ⟨hx, -, -⟩ := hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have hl : 0 < Real.log N := by linarith
    have hc : (Nat.primeCounting N : ℝ) ≤ (primesIco (loN N) N).card + loN N + 1 := by
      exact_mod_cast primeCounting_le_card (loN N) N
    have hlo := loN_le hx
    unfold rho
    have e1 : 16 * (1 / Real.log N) ^ 2 = 16 * N / Real.log N ^ 3 * Real.log N / N := by
      field_simp
    rw [e1, pow_one]
    have h1 : (Nat.primeCounting N : ℝ) * Real.log N / N ≤
        ((primesIco (loN N) N).card + loN N + 1) * Real.log N / N := by
      gcongr
    have h2 : ((primesIco (loN N) N).card + loN N + 1 : ℝ) * Real.log N / N =
        (primesIco (loN N) N).card * Real.log N / N + loN N * Real.log N / N +
          Real.log N / N := by ring
    have h3 : (loN N : ℝ) * Real.log N / N ≤ 16 * N / Real.log N ^ 3 * Real.log N / N := by
      gcongr
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN1
    unfold rho
    have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN1)
    have : ((primesIco (loN N) N).card : ℝ) ≤ Nat.primeCounting N := by
      exact_mod_cast card_primesIco_le _ _
    gcongr

theorem div_H_le {N : ℕ} (hN : 2 ≤ N) {x : ℝ} (hx : 0 ≤ x) :
    x / H N ≤ x * Real.log N ^ 2 / (universalFactor * N) := by
  have hU := universalFactor_pos
  have hC := universalFactor_le_singularFactor N
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  unfold H
  rw [div_div_eq_mul_div, mul_div_assoc, mul_div_assoc]
  gcongr

theorem tendsto_loN_div_H : Tendsto (fun N => (loN N : ℝ) / H N) atTop (nhds 0) := by
  have hU := universalFactor_pos
  have hb : Tendsto (fun N : ℕ => 16 / universalFactor * (1 / Real.log N)) atTop (nhds 0) := by
    simpa using tendsto_inv_log.const_mul (16 / universalFactor)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact div_nonneg (Nat.cast_nonneg _) (H_pos hN).le
  · filter_upwards [eventually_good, eventually_ge_atTop 2] with N hg hN
    have hx := hg.1
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hl : 0 < Real.log N := by linarith
    refine (div_H_le hN (Nat.cast_nonneg _)).trans ?_
    have h1 := loN_le hx
    calc (loN N : ℝ) * Real.log N ^ 2 / (universalFactor * N)
        ≤ 16 * N / Real.log N ^ 3 * Real.log N ^ 2 / (universalFactor * N) := by gcongr
      _ = 16 / universalFactor * (1 / Real.log N) := by field_simp

theorem card_primeFactors_le_log {N : ℕ} (hN : 1 ≤ N) :
    (N.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log N := by
  have h1 : 2 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p :=
    Finset.pow_card_le_prod _ _ _ fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd N)
  have h3 : ((2 ^ N.primeFactors.card : ℕ) : ℝ) ≤ N := by exact_mod_cast h1.trans h2
  rw [← Real.log_pow, ← Nat.cast_ofNat, ← Nat.cast_pow]
  exact Real.log_le_log (by positivity) h3

theorem tendsto_primeFactors_div_H :
    Tendsto (fun N => (N.primeFactors.card : ℝ) / H N) atTop (nhds 0) := by
  have hU := universalFactor_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : Tendsto (fun N : ℕ => 1 / (Real.log 2 * universalFactor) * (Real.log N ^ 3 / N))
      atTop (nhds 0) := by
    simpa using (tendsto_logpow_div 3).const_mul (1 / (Real.log 2 * universalFactor))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    exact div_nonneg (Nat.cast_nonneg _) (H_pos hN).le
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
    refine (div_H_le hN (Nat.cast_nonneg _)).trans ?_
    have h1 := card_primeFactors_le_log (N := N) (by omega)
    have h1' : (N.primeFactors.card : ℝ) ≤ Real.log N / Real.log 2 := by
      rw [le_div_iff₀ hl2]; exact h1
    calc (N.primeFactors.card : ℝ) * Real.log N ^ 2 / (universalFactor * N)
        ≤ Real.log N / Real.log 2 * Real.log N ^ 2 / (universalFactor * N) := by gcongr
      _ = 1 / (Real.log 2 * universalFactor) * (Real.log N ^ 3 / N) := by
        field_simp

/-! ## Box sums -/

theorem sum_primesIco_eq (a b : ℕ) (g : ℕ → ℝ) :
    ∑ p ∈ primesIco a b, g p = ∑ p ∈ Ico a b, if p.Prime then g p else 0 := by
  unfold primesIco; rw [sum_filter]

theorem boxes_sifted_sum (N r : ℕ) (D : Set (Fin r → ℝ)) (z : (Fin r → ℝ) → ℝ) :
    ((boxes N).map fun b => markedSifted N b D z).sum =
      ∑ p ∈ primesIco (loN N) N, (markCnt N r D z p : ℝ) := by
  unfold boxes
  rw [List.map_map]
  have e : ((fun b => markedSifted N b D z) ∘ dyBox N) = fun j =>
      ∑ p ∈ Ico (N / 2 ^ (j + 1)) (N / 2 ^ j),
        if p.Prime then (markCnt N r D z p : ℝ) else 0 := by
    funext j
    simp only [Function.comp_apply]
    rw [markedSifted_dyBox, sum_primesIco_eq]
  rw [e, dyadic_telescope, sum_primesIco_eq]
  rfl

theorem boxes_density_sum {N : ℕ} (hN : 2 ≤ N) (a : ℝ) :
    ((boxes N).map fun b => a * singularFactor N * b.card / Real.log N).sum =
      a * rho N * H N := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold boxes
  rw [List.map_map]
  have e : ((fun b : Box 1 => a * singularFactor N * b.card / Real.log N) ∘ dyBox N) =
      fun j => a * singularFactor N / Real.log N *
        ∑ p ∈ Ico (N / 2 ^ (j + 1)) (N / 2 ^ j), if p.Prime then (1 : ℝ) else 0 := by
    funext j
    simp only [Function.comp_apply]
    rw [dyBox_card, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    unfold primesIco
    ring
  rw [e, List.sum_map_mul_left, dyadic_telescope, ← sum_filter, sum_const, nsmul_eq_mul,
    mul_one]
  unfold rho H
  change a * singularFactor N / Real.log N * ((primesIco (loN N) N).card : ℝ) = _
  field_simp

theorem sum_primesIco_le_marked {N r : ℕ} {D : Set (Fin r → ℝ)} {z : (Fin r → ℝ) → ℝ}
    {h : ℝ} (hh : 0 < h) (hN : 2 ≤ N) (hD : ∀ t ∈ D, ∀ i, h ≤ t i) (a : ℕ) :
    ∑ p ∈ primesIco a N, (markCnt N r D z p : ℝ) ≤
      markedCount N r D z + (⌊1 / h⌋₊ ^ r : ℕ) * N.primeFactors.card := by
  rw [← sum_filter_add_sum_filter_not (primesIco a N) (fun p => p ∣ N), add_comm]
  push_cast
  gcongr
  · rw [markedCount_eq]
    push_cast
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) (fun _ _ _ => Nat.cast_nonneg _)
    simp only [primesIco, mem_filter, mem_Ico, primeInputs, mem_range] at hp ⊢
    exact ⟨hp.1.1.2, hp.1.2, hp.2⟩
  · have hsub : (primesIco a N).filter (fun p => p ∣ N) ⊆ N.primeFactors := by
      intro p hp
      simp only [primesIco, mem_filter, mem_Ico] at hp
      exact Nat.mem_primeFactors.mpr ⟨hp.1.2, hp.2, by omega⟩
    calc ∑ p ∈ (primesIco a N).filter (fun p => p ∣ N), (markCnt N r D z p : ℝ)
        ≤ ∑ _p ∈ (primesIco a N).filter (fun p => p ∣ N), ((⌊1 / h⌋₊ ^ r : ℕ) : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          simp only [primesIco, mem_filter, mem_Ico] at hp
          exact_mod_cast markCnt_le hh hN hD hp.1.2.pos hp.1.1.2
      _ = ((primesIco a N).filter (fun p => p ∣ N)).card * ((⌊1 / h⌋₊ ^ r : ℕ) : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (N.primeFactors.card : ℝ) * ((⌊1 / h⌋₊ ^ r : ℕ) : ℝ) := by
          gcongr
      _ = _ := by push_cast; ring

theorem marked_le_sum_primesIco {N r : ℕ} {D : Set (Fin r → ℝ)} {z : (Fin r → ℝ) → ℝ}
    {h : ℝ} (hh : 0 < h) (hN : 2 ≤ N) (hD : ∀ t ∈ D, ∀ i, h ≤ t i) {a : ℕ} (haN : a ≤ N) :
    (markedCount N r D z : ℝ) ≤
      ∑ p ∈ primesIco a N, (markCnt N r D z p : ℝ) + (⌊1 / h⌋₊ ^ r : ℕ) * a := by
  rw [markedCount_eq]
  push_cast
  have hsub : primeInputs N ⊆ primesIco a N ∪ (range a).filter Nat.Prime := by
    intro p hp
    simp only [primeInputs, primesIco, mem_filter, mem_range, mem_Ico, mem_union] at hp ⊢
    by_cases ha : a ≤ p
    · exact Or.inl ⟨⟨ha, hp.1⟩, hp.2.1⟩
    · exact Or.inr ⟨by omega, hp.2.1⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)).trans ?_
  have hu := Finset.sum_union_inter (s₁ := primesIco a N) (s₂ := (range a).filter Nat.Prime)
    (f := fun p => (markCnt N r D z p : ℝ))
  have hi : 0 ≤ ∑ p ∈ primesIco a N ∩ (range a).filter Nat.Prime, (markCnt N r D z p : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine le_trans (b := ∑ p ∈ primesIco a N, (markCnt N r D z p : ℝ) +
    ∑ p ∈ (range a).filter Nat.Prime, (markCnt N r D z p : ℝ)) (by linarith)
    (add_le_add_right ?_ _)
  calc ∑ p ∈ (range a).filter Nat.Prime, (markCnt N r D z p : ℝ)
      ≤ ∑ p ∈ (range a).filter Nat.Prime, ((⌊1 / h⌋₊ ^ r : ℕ) : ℝ) := by
        refine sum_le_sum fun p hp => ?_
        simp only [mem_filter, mem_range] at hp
        exact_mod_cast markCnt_le hh hN hD hp.2.pos (by omega)
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        have : (((range a).filter Nat.Prime).card : ℝ) ≤ a := by
          exact_mod_cast (card_filter_le _ _).trans (card_range a).le
        push_cast
        nlinarith [show (0 : ℝ) ≤ (⌊1 / h⌋₊ : ℝ) ^ r by positivity]

/-! ## The cover theorems -/

theorem eventually_small_of_tendsto {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0)) (K : ℝ)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ N in atTop, K * u N ≤ δ :=
  (hu.const_mul K).eventually (ge_mem_nhds (by simpa using hδ))

theorem eventually_rho_close {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ N in atTop, |rho N - 1| ≤ δ := by
  filter_upwards [Metric.tendsto_nhds.mp tendsto_rho δ hδ] with N hN
  exact (Real.dist_eq _ _ ▸ hN).le

theorem rho_mul_ge {I η ρ δ : ℝ} (hη : η ≤ 1) (hη0 : 0 ≤ η) (hρ : |ρ - 1| ≤ δ / (|I| + 1)) :
    |(I + η) * ρ - (I + η)| ≤ δ ∧ |(I - η) * ρ - (I - η)| ≤ δ := by
  have hI : 0 < |I| + 1 := by positivity
  have hb : (|I| + 1) * |ρ - 1| ≤ δ := by rwa [le_div_iff₀' hI] at hρ
  have h1 : |I + η| ≤ |I| + 1 := (abs_add_le _ _).trans (by rw [abs_of_nonneg hη0]; linarith)
  have h2 : |I - η| ≤ |I| + 1 := (abs_sub _ _).trans (by rw [abs_of_nonneg hη0]; linarith)
  constructor
  · rw [show (I + η) * ρ - (I + η) = (I + η) * (ρ - 1) by ring, abs_mul]
    exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans hb
  · rw [show (I - η) * ρ - (I - η) = (I - η) * (ρ - 1) by ring, abs_mul]
    exact (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)).trans hb

theorem boxes_length_le {N : ℕ} (hx : 2 ≤ Real.log N) :
    ((boxes N).length : ℝ) ≤ Real.log N ^ (3 : ℝ) := by
  rw [boxes_length, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact Jc_le hx

theorem cover_lower {f : ℝ → ℝ} (hL : MarkedTransferLower f) {r : ℕ}
    (m : MarkedTerm r) (h : ℝ) (hreg : m.Regular h) (hlow : m.LowerHyp 1) :
    AsymptoticLower (markedNormalized r m.D m.z) (markedDensity f m.D m.z m.T) := by
  intro ε hε
  set I := markedDensity f m.D m.z m.T
  set K : ℝ := ((⌊1 / h⌋₊ ^ r : ℕ) : ℝ)
  have hD : ∀ t ∈ m.D, ∀ i, h ≤ t i := fun t ht i => ((hreg.mem t ht).2 i).1
  set η := min (ε / 4) 1 with hηdef
  have hη : 0 < η := lt_min (by linarith) one_pos
  have hη1 : η ≤ ε / 4 := min_le_left _ _
  have hη2 : η ≤ 1 := min_le_right _ _
  obtain ⟨N₀, hN₀⟩ := hL (1 / 2) 4 h 1 r m (by norm_num) (by norm_num) hreg hlow 3 η hη
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((eventually_rho_close (δ := ε / 4 / (|I| + 1)) (by positivity)).and
      ((eventually_small_of_tendsto tendsto_primeFactors_div_H K (δ := ε / 4) (by linarith)).and
        (eventually_good.and (eventually_ge_atTop (max N₀ 2)))))
  refine ⟨N₁, fun N hN he => ?_⟩
  obtain ⟨hρN, hωN, ⟨hx, hE, hE'⟩, hNN⟩ := hN₁ N hN
  have hN2 : 2 ≤ N := le_of_max_le_right hNN
  have key := hN₀ N (le_of_max_le_left hNN) he (boxes N) (boxes_length_le hx)
    (boxes_admissible hx hE hE')
  rw [boxes_sifted_sum, boxes_density_sum hN2] at key
  have hsum := sum_primesIco_le_marked (z := m.z) hreg.h_pos hN2 hD (loN N)
  have hH := H_pos hN2
  have hKω : K * N.primeFactors.card ≤ ε / 4 * H N := by
    rw [mul_div_assoc', div_le_iff₀ hH] at hωN; exact hωN
  have hs := (rho_mul_ge hη2 hη.le hρN).2
  have hs' : I - ε ≤ (I - η) * rho N - η - ε / 4 := by
    linarith [neg_abs_le ((I - η) * rho N - (I - η))]
  have := mul_le_mul_of_nonneg_right hs' hH.le
  unfold markedNormalized
  rw [le_div_iff₀ hH]
  nlinarith

theorem cover_upper {F : ℝ → ℝ} (hU : MarkedTransferUpper F) {r : ℕ}
    (m : MarkedTerm r) (h : ℝ) (hreg : m.Regular h) (hup : m.UpperHyp 1) :
    AsymptoticUpper (markedNormalized r m.D m.z) (markedDensity F m.D m.z m.T) := by
  intro ε hε
  set I := markedDensity F m.D m.z m.T
  set K : ℝ := ((⌊1 / h⌋₊ ^ r : ℕ) : ℝ)
  have hD : ∀ t ∈ m.D, ∀ i, h ≤ t i := fun t ht i => ((hreg.mem t ht).2 i).1
  set η := min (ε / 4) 1 with hηdef
  have hη : 0 < η := lt_min (by linarith) one_pos
  have hη1 : η ≤ ε / 4 := min_le_left _ _
  have hη2 : η ≤ 1 := min_le_right _ _
  obtain ⟨N₀, hN₀⟩ := hU (1 / 2) 4 h 1 r m (by norm_num) (by norm_num) hreg hup 3 η hη
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((eventually_rho_close (δ := ε / 4 / (|I| + 1)) (by positivity)).and
      ((eventually_small_of_tendsto tendsto_loN_div_H K (δ := ε / 4) (by linarith)).and
        (eventually_good.and (eventually_ge_atTop (max N₀ 2)))))
  refine ⟨N₁, fun N hN he => ?_⟩
  obtain ⟨hρN, hloN, ⟨hx, hE, hE'⟩, hNN⟩ := hN₁ N hN
  have hN2 : 2 ≤ N := le_of_max_le_right hNN
  have key := hN₀ N (le_of_max_le_left hNN) he (boxes N) (boxes_length_le hx)
    (boxes_admissible hx hE hE')
  rw [boxes_sifted_sum, boxes_density_sum hN2] at key
  have hsum := marked_le_sum_primesIco (z := m.z) (a := loN N) hreg.h_pos hN2 hD
    (Nat.div_le_self _ _)
  have hH := H_pos hN2
  have hKlo : K * loN N ≤ ε / 4 * H N := by
    rw [mul_div_assoc', div_le_iff₀ hH] at hloN; exact hloN
  have hs := (rho_mul_ge hη2 hη.le hρN).1
  have hs' : (I + η) * rho N + η + ε / 4 ≤ I + ε := by
    linarith [le_abs_self ((I + η) * rho N - (I + η))]
  have := mul_le_mul_of_nonneg_right hs' hH.le
  unfold markedNormalized
  rw [div_le_iff₀ hH]
  nlinarith

end Goldbach1745928.V7.Weight
