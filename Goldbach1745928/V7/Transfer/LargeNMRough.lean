import Goldbach1745928.V7.Transfer.LargeNMDefs
import Goldbach1745928.V7.Transfer.LargeRoughSWIdent

/-!
# V7 `lem:no-medium-slot`: the truncated roughness expansion and its exceptional set
-/

open Finset
open scoped Classical ArithmeticFunction.Moebius

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction

theorem smoothPart_dvd_of_dvd {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) (z : ℝ) :
    Lichtman.smoothPart m z ∣ Lichtman.smoothPart n z := by
  have hm : m ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp h)
  have hle := (Nat.factorization_le_iff_dvd hm hn).mpr h
  unfold Lichtman.smoothPart
  refine (Finset.prod_dvd_prod_of_dvd _ (fun p => p ^ n.factorization p) fun p _ =>
    pow_dvd_pow p (hle p)).trans (Finset.prod_dvd_prod_of_subset _ _ _ ?_)
  intro p hp
  simp only [mem_filter, Nat.support_factorization] at hp ⊢
  exact ⟨Nat.primeFactors_mono h hn hp.1, hp.2⟩

theorem smoothPart_eq_self_of_smooth {b : ℕ} (hb : b ≠ 0) {z : ℝ}
    (hs : ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ z) : Lichtman.smoothPart b z = b := by
  unfold Lichtman.smoothPart
  rw [Finset.filter_true_of_mem]
  · exact Nat.prod_factorization_pow_eq_self hb
  · intro p hp
    rw [Nat.support_factorization] at hp
    exact hs p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

theorem squarefree_dvd_primorial_iff {b : ℕ} (hb : Squarefree b) {z : ℝ} (hz : 0 ≤ z) :
    b ∣ primorial ⌊z⌋₊ ↔ ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ z := by
  constructor
  · intro hd p hp hpb
    have hmem := RoughSW.primeFactors_primorial_subset ⌊z⌋₊
      (Nat.mem_primeFactors.mpr ⟨hp, hpb.trans hd, (primorial_pos _).ne'⟩)
    rw [Nat.primesBelow, mem_filter, mem_range] at hmem
    exact (Nat.le_floor_iff hz).mp (by omega)
  · intro hs
    rw [← Nat.prod_primeFactors_of_squarefree hb]
    unfold primorial
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    rw [mem_filter, mem_range]
    exact ⟨Nat.lt_succ_of_le (Nat.le_floor (hs p hpp (Nat.dvd_of_mem_primeFactors hp))), hpp⟩

theorem rtil_eq_roughInd {z E : ℝ} (hz : 0 ≤ z) {n : ℕ} (hn : n ≠ 0)
    (hs : (Lichtman.smoothPart n z : ℝ) ≤ E) : rtil z E n = roughInd z n := by
  have hR : roughInd z n = if n.Coprime (primorial ⌊z⌋₊) then (1 : ℝ) else 0 := by
    unfold roughInd
    exact if_congr (RoughSW.rough_iff_coprime_primorial hz n) rfl rfl
  rw [hR, RoughSW.ident_one hn]
  unfold rtil
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [mul_one]
  have hbn := Nat.dvd_of_mem_divisors hb
  have hb0 : b ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hb)
  unfold lamT
  by_cases hsq : Squarefree b
  · have hiff := squarefree_dvd_primorial_iff hsq hz
    by_cases hsm : ∀ p : ℕ, p.Prime → p ∣ b → (p : ℝ) ≤ z
    · have hbE : (b : ℝ) ≤ E := by
        have h1 := smoothPart_dvd_of_dvd hbn hn z
        rw [smoothPart_eq_self_of_smooth hb0 hsm] at h1
        have h2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (Lichtman.smoothPart_ne_zero n z)) h1
        exact le_trans (by exact_mod_cast h2) hs
      rw [if_pos ⟨hsq, hsm, hbE⟩, if_pos (hiff.mpr hsm)]
    · rw [if_neg (fun h => hsm h.2.1), if_neg (fun h => hsm (hiff.mp h))]
  · simp [moebius_eq_zero_of_not_squarefree hsq]

theorem abs_lamT_le (z E : ℝ) (e : ℕ) : |lamT z E e| ≤ 1 := by
  unfold lamT
  split_ifs
  · exact_mod_cast abs_moebius_le_one
  · simp

theorem abs_rtil_le (z E : ℝ) (n : ℕ) : |rtil z E n| ≤ (n.divisors.card : ℝ) := by
  unfold rtil
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa using Finset.sum_le_sum fun e (_ : e ∈ n.divisors) => abs_lamT_le z E e

theorem sum_abs_lamT_le (z : ℝ) {E : ℝ} (hE : 0 ≤ E) (s : Finset ℕ) :
    ∑ e ∈ s, |lamT z E e| ≤ E := by
  have hsub : ∑ e ∈ s, |lamT z E e| = ∑ e ∈ s.filter (· ∈ Icc 1 ⌊E⌋₊), |lamT z E e| := by
    rw [Finset.sum_filter_of_ne]
    intro e _ he
    by_contra hmem
    apply he
    unfold lamT
    rw [if_neg]
    · simp
    rintro ⟨hsq, -, heE⟩
    apply hmem
    rw [mem_Icc]
    refine ⟨Nat.pos_of_ne_zero ?_, Nat.le_floor heE⟩
    rintro rfl
    exact not_squarefree_zero hsq
  rw [hsub]
  calc ∑ e ∈ s.filter (· ∈ Icc 1 ⌊E⌋₊), |lamT z E e|
      ≤ ∑ e ∈ s.filter (· ∈ Icc 1 ⌊E⌋₊), (1 : ℝ) :=
        Finset.sum_le_sum fun e _ => abs_lamT_le z E e
    _ = ((s.filter (· ∈ Icc 1 ⌊E⌋₊)).card : ℝ) := by simp
    _ ≤ ((Icc 1 ⌊E⌋₊).card : ℝ) := by
        exact_mod_cast Finset.card_le_card fun e he => (mem_filter.mp he).2
    _ ≤ E := by rw [Nat.card_Icc]; simpa using Nat.floor_le hE

theorem dyadic_two_pow (k : ℕ) : Lichtman.dyadic ((2 : ℝ) ^ k) = Ioc (2 ^ k) (2 ^ (k + 1)) := by
  unfold Lichtman.dyadic
  have h1 : (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) := by push_cast; rfl
  have h2 : 2 * (2 : ℝ) ^ k = ((2 ^ (k + 1) : ℕ) : ℝ) := by push_cast; ring
  rw [h2, h1, Nat.floor_natCast, Nat.floor_natCast]

theorem card_le_mul_sum_inv_totient {F : Finset ℕ} {M : ℕ} (hF : ∀ q ∈ F, 0 < q ∧ q ≤ M) :
    (F.card : ℝ) ≤ M * ∑ q ∈ F, (1 : ℝ) / q.totient := by
  rw [Finset.mul_sum, Finset.card_eq_sum_ones]
  push_cast
  refine Finset.sum_le_sum fun q hq => ?_
  obtain ⟨hq0, hqM⟩ := hF q hq
  have ht : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have ht' : (q.totient : ℝ) ≤ M := by exact_mod_cast (Nat.totient_le q).trans hqM
  rw [mul_one_div, le_div_iff₀ ht]
  simpa using ht'

theorem sum_range_two_pow_succ_le (L : ℕ) : ∑ k ∈ range L, (2 : ℝ) ^ (k + 1) ≤ 2 ^ (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ, pow_succ 2 (L + 1)]; linarith

theorem smoothPart_of_le_one {n : ℕ} (hn : n ≤ 1) (z : ℝ) : Lichtman.smoothPart n z = 1 := by
  interval_cases n <;> simp [Lichtman.smoothPart]

theorem excSet_card (A : ℝ) (hA : 0 < A) :
    ∃ K N₀ : ℝ, ∀ N : ℕ, N₀ ≤ N → ((excSet N).card : ℝ) ≤ K * N / Real.log N ^ A := by
  obtain ⟨K, X₀, hK⟩ := Lichtman.smoothModuliRecip A hA
  refine ⟨4 * K, max X₀ 16, fun N hN => ?_⟩
  set x : ℝ := (N : ℝ) with hxdef
  have hx16 : 16 ≤ x := le_trans (le_max_right _ _) hN
  have hX : X₀ ≤ x := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N := by rw [hxdef] at hx16; exact_mod_cast hx16
  set B := K / Real.log x ^ A with hBdef
  set P : ℕ → Prop := fun q =>
    x ^ (1 / Real.log (Real.log x)) < (Lichtman.smoothPart q (Lichtman.z0 x) : ℝ) with hPdef
  have hy1 : 1 ≤ x ^ (1 / Real.log (Real.log x)) := by
    apply Real.one_le_rpow (by linarith)
    apply div_nonneg zero_le_one
    apply Real.log_nonneg
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    linarith
  have hB : 0 ≤ B :=
    le_trans (sum_nonneg fun q _ => by positivity) (hK x hX 1 le_rfl (by linarith))
  set L := Nat.log 2 N + 1 with hL
  have hsub : excSet N ⊆ (range L).biUnion fun k => (Lichtman.dyadic ((2 : ℝ) ^ k)).filter P := by
    intro n hn
    rw [excSet, mem_filter, mem_range] at hn
    obtain ⟨hnN, hnP⟩ := hn
    have hn2 : 2 ≤ n := by
      by_contra h
      rw [smoothPart_of_le_one (by omega)] at hnP
      unfold yNM at hnP
      push_cast at hnP
      linarith
    rw [mem_biUnion]
    refine ⟨Nat.log 2 (n - 1), ?_, ?_⟩
    · rw [mem_range]
      have := Nat.log_mono_right (b := 2) (show n - 1 ≤ N by omega)
      omega
    · rw [mem_filter, dyadic_two_pow]
      refine ⟨?_, hnP⟩
      rw [mem_Ioc]
      have h1 := Nat.pow_log_le_self 2 (show n - 1 ≠ 0 by omega)
      have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n - 1)
      omega
  have hk : ∀ k ∈ range L,
      (((Lichtman.dyadic ((2 : ℝ) ^ k)).filter P).card : ℝ) ≤ 2 ^ (k + 1) * B := by
    intro k hk
    have hkN : 2 ^ k ≤ N := by
      rw [mem_range] at hk
      exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
        (Nat.pow_log_le_self 2 (by omega : N ≠ 0))
    have hQ1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hQx : (2 : ℝ) ^ k ≤ x := by rw [hxdef]; exact_mod_cast hkN
    have hsum := hK x hX _ hQ1 hQx
    have hc := card_le_mul_sum_inv_totient
      (F := (Lichtman.dyadic ((2 : ℝ) ^ k)).filter P) (M := 2 ^ (k + 1)) (by
        intro q hq
        rw [mem_filter, dyadic_two_pow, mem_Ioc] at hq
        exact ⟨by omega, hq.1.2⟩)
    push_cast at hc
    exact hc.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  have hpow : (2 : ℝ) ^ (L + 1) ≤ 4 * x := by
    have h1 : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 ^ (Nat.log 2 N) : ℕ) : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast h1
    have h3 : (2 : ℝ) ^ (L + 1) = 4 * 2 ^ (Nat.log 2 N) := by rw [hL]; ring
    push_cast at h2
    linarith
  calc ((excSet N).card : ℝ)
      ≤ ∑ k ∈ range L, (((Lichtman.dyadic ((2 : ℝ) ^ k)).filter P).card : ℝ) := by
        exact_mod_cast (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ k ∈ range L, (2 : ℝ) ^ (k + 1) * B := sum_le_sum hk
    _ = (∑ k ∈ range L, (2 : ℝ) ^ (k + 1)) * B := by rw [sum_mul]
    _ ≤ 2 ^ (L + 1) * B := mul_le_mul_of_nonneg_right (sum_range_two_pow_succ_le L) hB
    _ ≤ (4 * x) * B := mul_le_mul_of_nonneg_right hpow hB
    _ = 4 * K * x / Real.log x ^ A := by rw [hBdef]; ring

end Goldbach1745928.V7.Transfer
