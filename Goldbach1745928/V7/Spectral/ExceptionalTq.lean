import Goldbach1745928.V7.Spectral.ExceptionalT

/-!
# Lichtman's `T` in the proof of (9.19), concrete form (owner: spec2)

`∑_{q∈L} ‖∑_{N<m,n≤N₁} KS_q(m,n; w(·Y))‖ ≪_ε (NY)^ε (NY + N²)` for any finite set `L` of
levels.
-/

noncomputable section

open Complex Finset MeasureTheory

namespace Goldbach1745928.V7.Spectral

/-- `A_k = ∑_{a<m,n≤N₁} S(m,n;k) w(4πY√(mn)/k)`. -/
def Ak (w : ℝ → ℂ) (Y : ℝ) (a N1 k : ℕ) : ℂ :=
  ∑ m ∈ Ioc a N1, ∑ n ∈ Ioc a N1, kloosterman m n k *
    w (4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n))

lemma sqrt_mn_le {a N1 m n : ℕ} (hm : m ∈ Ioc a N1) (hn : n ∈ Ioc a N1) :
    a < Real.sqrt ((m : ℝ) * n) ∧ Real.sqrt ((m : ℝ) * n) ≤ N1 := by
  have hm' := Finset.mem_Ioc.mp hm
  have hn' := Finset.mem_Ioc.mp hn
  have h1 : (a : ℝ) + 1 ≤ m := by exact_mod_cast hm'.1
  have h2 : (a : ℝ) + 1 ≤ n := by exact_mod_cast hn'.1
  have h3 : (m : ℝ) ≤ N1 := by exact_mod_cast hm'.2
  have h4 : (n : ℝ) ≤ N1 := by exact_mod_cast hn'.2
  have ha : (0 : ℝ) ≤ a := by positivity
  constructor
  · rw [Real.lt_sqrt ha]; nlinarith
  · rw [Real.sqrt_le_left (by positivity)]; nlinarith

lemma arg_eq (Y : ℝ) (m n k : ℕ) :
    4 * Real.pi * Real.sqrt (|(((m : ℕ) : ℤ) : ℝ) * (((n : ℕ) : ℤ) : ℝ)|) / k * Y =
      4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n) := by
  push_cast
  rw [abs_of_nonneg (by positivity)]
  ring

/-- The inner sum at level `q` as a sum over moduli `k ≤ K₀`, `q ∣ k`. -/
lemma inner_eq {w : ℝ → ℂ} (hsupp : Function.support w ⊆ Set.Icc 1 2) {Y : ℝ} (hY : 0 < Y)
    (q a N1 K0 : ℕ) (hK0 : 4 * Real.pi * Y * N1 < K0 + 1) :
    ∑ m ∈ Ioc a N1, ∑ n ∈ Ioc a N1,
        kloostermanSide q 1 1 (m : ℤ) (n : ℤ) (fun x => w (x * Y)) =
      ∑ k ∈ Icc 1 K0, if q ∣ k then (((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Ak w Y a N1 k else 0 := by
  have hks : ∀ m ∈ Ioc a N1, ∀ n ∈ Ioc a N1,
      kloostermanSide q 1 1 (m : ℤ) (n : ℤ) (fun x => w (x * Y)) =
        ∑ k ∈ Icc 1 K0, if q ∣ k then (((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * (kloosterman m n k *
          w (4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n))) else 0 := by
    intro m hm n hn
    rw [kloostermanSide_infty (m : ℤ) (n : ℤ) _ K0, Finset.sum_filter]
    · refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs
      · rw [arg_eq]; ring
      · rfl
    · intro k hk
      rw [arg_eq]
      apply Function.notMem_support.mp
      intro hmem
      have h1 := (hsupp hmem).1
      have hk' : (K0 : ℝ) + 1 ≤ k := by exact_mod_cast hk
      have hs := (sqrt_mn_le hm hn).2
      have hkpos : (0 : ℝ) < k := by linarith [show (0 : ℝ) ≤ K0 by positivity]
      have : 4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n) < 1 := by
        rw [div_mul_eq_mul_div, div_lt_one hkpos]
        have := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * Real.pi * Y)
        linarith
      linarith
  rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => hks m hm n hn]
  have e : ∀ m ∈ Ioc a N1, (∑ n ∈ Ioc a N1, ∑ k ∈ Icc 1 K0, if q ∣ k then
      (((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * (kloosterman m n k *
        w (4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n))) else 0) =
      ∑ k ∈ Icc 1 K0, ∑ n ∈ Ioc a N1, if q ∣ k then
      (((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * (kloosterman m n k *
        w (4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n))) else 0 := fun m _ => Finset.sum_comm
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · unfold Ak; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
  · simp

lemma levels_sum_le (L : Finset ℕ) (X : ℕ → ℂ) (K0 : ℕ) :
    ∑ q ∈ L, ‖∑ k ∈ Icc 1 K0, if q ∣ k then X k else 0‖ ≤
      ∑ k ∈ Icc 1 K0, (k.divisors.card : ℝ) * ‖X k‖ := by
  calc ∑ q ∈ L, ‖∑ k ∈ Icc 1 K0, if q ∣ k then X k else 0‖
      ≤ ∑ q ∈ L, ∑ k ∈ Icc 1 K0, if q ∣ k then ‖X k‖ else 0 := by
        refine Finset.sum_le_sum fun q _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun k _ => ?_)
        split_ifs <;> simp
    _ = ∑ k ∈ Icc 1 K0, ∑ q ∈ L, if q ∣ k then ‖X k‖ else 0 := Finset.sum_comm
    _ ≤ _ := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        exact_mod_cast Finset.card_le_card fun q hq => by
          rw [Nat.mem_divisors]; exact ⟨(Finset.mem_filter.mp hq).2, hk0⟩

lemma Ak_eq_zero {w : ℝ → ℂ} (hsupp : Function.support w ⊆ Set.Icc 1 2) {Y : ℝ} (hY : 0 < Y)
    {a N1 k : ℕ} (hk : 1 ≤ k) (hka : (k : ℝ) ≤ 2 * Real.pi * Y * a) : Ak w Y a N1 k = 0 := by
  unfold Ak
  refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun n hn => ?_
  have hz : w (4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n)) = 0 := by
    apply Function.notMem_support.mp
    intro hmem
    have h2 := (hsupp hmem).2
    have hs := (sqrt_mn_le hm hn).1
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
    have : 2 < 4 * Real.pi * Y / k * Real.sqrt ((m : ℝ) * n) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hkpos]
      have := mul_lt_mul_of_pos_left hs (by positivity : 0 < 4 * Real.pi * Y)
      nlinarith
    linarith
  rw [hz, mul_zero]

lemma Ak_div_le {w : ℝ → ℂ} (hsupp : Function.support w ⊆ Set.Icc 1 2) {Y : ℝ} (hY : 0 < Y)
    {a N1 k : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k) :
    ‖(((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Ak w Y a N1 k‖ ≤
      ‖Ak w Y a N1 k‖ / (2 * Real.pi * Y * a) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  by_cases h : (k : ℝ) ≤ 2 * Real.pi * Y * a
  · rw [Ak_eq_zero hsupp hY hk h]; simp
  · push Not at h
    rw [div_eq_mul_one_div _ (2 * Real.pi * Y * a), mul_comm]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) h.le)
      (norm_nonneg _)

set_option maxHeartbeats 1000000 in
/-- Lichtman's bound for `T` ((9.19) proof): for any finite set `L` of levels,
`∑_{q∈L} ‖∑_{N<m,n≤N₁} KS_q(m,n; w(·Y))‖ ≤ C (NY)^ε (NY + N²)`. -/
theorem T_levels {w : ℝ → ℂ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hsupp : Function.support w ⊆ Set.Icc 1 2) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : Finset ℕ) (N Y : ℝ), 1 ≤ N → 1 ≤ Y →
      ∀ N1 : ℕ, ⌊N⌋₊ < N1 → N1 ≤ ⌊2 * N⌋₊ →
      ∑ q ∈ L, ‖∑ m ∈ Ioc ⌊N⌋₊ N1, ∑ n ∈ Ioc ⌊N⌋₊ N1,
          kloostermanSide q 1 1 (m : ℤ) (n : ℤ) (fun x => w (x * Y))‖ ≤
        C * (N * Y) ^ ε * (N * Y + N ^ 2) := by
  intro ε hε
  obtain ⟨hcs, hsm⟩ := wexp_facts hw hsupp
  obtain ⟨G, hGc, hGi, hG⟩ := sep_repr hcs hsm
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨C1, hC1, hkl⟩ := kl_box_bound (ε / 4) hε4
  obtain ⟨Kτ, hKτ, hτ⟩ := Kl.tau_bound hε4
  set Cs := sepConst G
  have hCs : 0 ≤ Cs := integral_nonneg fun ξ => by positivity
  refine ⟨Kτ * Cs * (4 * C1) * (16 * Real.pi) ^ ε * (64 * Real.pi), by positivity, ?_⟩
  intro L N Y hN hY N1 h1 h2
  set a := ⌊N⌋₊
  have ha : 1 ≤ a := Nat.le_floor (by simpa using hN)
  have hY0 : 0 < Y := by linarith
  have hN0 : 0 < N := by linarith
  have hNa : N < a + 1 := Nat.lt_floor_add_one N
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have haN : N ≤ 2 * a := by linarith
  have hN1 : (N1 : ℝ) ≤ 2 * N := (Nat.cast_le.mpr h2).trans (Nat.floor_le (by positivity))
  have hN11 : (1 : ℝ) ≤ N1 := by exact_mod_cast (show 1 ≤ N1 by omega)
  set K0 := ⌊4 * Real.pi * Y * N1⌋₊
  have hK0 : 4 * Real.pi * Y * N1 < K0 + 1 := Nat.lt_floor_add_one _
  have hK0le : (K0 : ℝ) ≤ 4 * Real.pi * Y * N1 := Nat.floor_le (by positivity)
  have hK01 : 1 ≤ K0 := Nat.le_floor (by
    push_cast; nlinarith [Real.pi_gt_three, mul_le_mul hY hN11 zero_le_one (by linarith)])
  have hK01' : (1 : ℝ) ≤ K0 := by exact_mod_cast hK01
  -- step 1: rewrite and sum over levels
  simp_rw [inner_eq hsupp hY0 _ a N1 K0 hK0]
  refine (levels_sum_le L _ K0).trans ?_
  -- step 2: divisor bound and 1/k
  set X := 16 * Real.pi * N * Y
  have hX1 : 1 ≤ X := by nlinarith [Real.pi_gt_three, mul_le_mul hN hY zero_le_one (by linarith)]
  have hK0X : (K0 : ℝ) ≤ X := by
    have := mul_le_mul_of_nonneg_left hN1 (by positivity : 0 ≤ 4 * Real.pi * Y)
    have : 4 * Real.pi * Y * (2 * N) ≤ X := by
      simp only [X]; nlinarith [Real.pi_pos, mul_pos hN0 hY0]
    linarith
  have hstep : ∀ k ∈ Icc 1 K0, (k.divisors.card : ℝ) *
      ‖(((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Ak w Y a N1 k‖ ≤
      Kτ * X ^ (ε / 4) / (2 * Real.pi * Y * a) * ‖Ak w Y a N1 k‖ := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hkK := (Finset.mem_Icc.mp hk).2
    have hkX : (k : ℝ) ≤ X := (Nat.cast_le.mpr hkK).trans hK0X
    have ht : (k.divisors.card : ℝ) ≤ Kτ * X ^ (ε / 4) :=
      (hτ k).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hkX hε4.le) hKτ.le)
    have hd := Ak_div_le (N1 := N1) hsupp hY0 ha hk1
    calc (k.divisors.card : ℝ) * ‖(((1 : ℝ) / (k : ℝ) : ℝ) : ℂ) * Ak w Y a N1 k‖
        ≤ (Kτ * X ^ (ε / 4)) * (‖Ak w Y a N1 k‖ / (2 * Real.pi * Y * a)) :=
          mul_le_mul ht hd (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum]
  -- step 3: T_sum with Theorem 9.4
  set B := 4 * C1 * ((K0 : ℝ) * N1 * N1) ^ (ε / 4) * ((K0 : ℝ) ^ 2 + K0 * N1 * N1)
  have hT : ∑ k ∈ Icc 1 K0, ‖Ak w Y a N1 k‖ ≤ Cs * B := by
    have := T_sum hG hGc hGi (Icc 1 K0) (fun k : ℕ => 4 * Real.pi * Y / k)
      (fun k hk => ?_) (fun k m n => kloosterman m n k) ha h1 (inv_sum_le_two hN h2)
      (B := B) (fun M' hM1 hM2 N' hN1' hN2 =>
        hkl K0 a M' N' N1 hK01 ha hM1.le hN1'.le hM2 hN2)
    · exact this
    · have : (0 : ℝ) < k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      positivity
  -- step 4: numerics
  have hB0 : 0 ≤ B := by positivity
  have hKN : (K0 : ℝ) * N1 * N1 ≤ X ^ 3 := by
    have hN1X : (N1 : ℝ) ≤ X := by
      simp only [X]; nlinarith [Real.pi_gt_three, mul_le_mul hN hY zero_le_one (by linarith)]
    have := mul_le_mul (mul_le_mul hK0X hN1X (by positivity) (by positivity)) hN1X
      (by positivity) (by positivity)
    calc _ ≤ X * X * X := this
      _ = X ^ 3 := by ring
  have hpow : ((K0 : ℝ) * N1 * N1) ^ (ε / 4) ≤ X ^ (3 * (ε / 4)) := by
    rw [Real.rpow_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hKN) hε4.le
  have hpoly : ((K0 : ℝ) ^ 2 + K0 * N1 * N1) / (2 * Real.pi * Y * a) ≤
      64 * Real.pi * (N * Y + N ^ 2) := by
    rw [div_le_iff₀ (by positivity)]
    have hK2 : (K0 : ℝ) ≤ 8 * Real.pi * Y * N := by
      have := mul_le_mul_of_nonneg_left hN1 (by positivity : 0 ≤ 4 * Real.pi * Y)
      linarith
    have hY1 : (0 : ℝ) ≤ Y * a := by positivity
    have e1 : (K0 : ℝ) ^ 2 ≤ (8 * Real.pi * Y * N) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hK2 2
    have e2 : (K0 : ℝ) * N1 * N1 ≤ (8 * Real.pi * Y * N) * (2 * N) * (2 * N) := by
      gcongr
    have e3 : (8 * Real.pi * Y * N) ^ 2 + (8 * Real.pi * Y * N) * (2 * N) * (2 * N) ≤
        64 * Real.pi * (N * Y + N ^ 2) * (2 * Real.pi * Y * a) := by
      have hpi := Real.pi_gt_three
      have hNa2 : N ≤ 2 * a := haN
      have : 0 ≤ Real.pi * Y := by positivity
      have k1 := mul_le_mul_of_nonneg_left hNa2 (by positivity : 0 ≤ 64 * Real.pi ^ 2 * Y ^ 2 * N)
      have k2 := mul_le_mul_of_nonneg_left hNa2 (by positivity : 0 ≤ 32 * Real.pi * Y * N ^ 2)
      have k3 : 0 ≤ (Real.pi * Y * N ^ 2 * a) * (2 * Real.pi - 1) := by
        apply mul_nonneg (by positivity); linarith
      nlinarith [k1, k2, k3]
    linarith
  have hXe : X ^ (ε / 4) * X ^ (3 * (ε / 4)) = (16 * Real.pi) ^ ε * (N * Y) ^ ε := by
    rw [← Real.rpow_add (by positivity), show ε / 4 + 3 * (ε / 4) = ε by ring]
    simp only [X]
    rw [show 16 * Real.pi * N * Y = (16 * Real.pi) * (N * Y) by ring,
      Real.mul_rpow (by positivity) (by positivity)]
  calc Kτ * X ^ (ε / 4) / (2 * Real.pi * Y * a) * ∑ k ∈ Icc 1 K0, ‖Ak w Y a N1 k‖
      ≤ Kτ * X ^ (ε / 4) / (2 * Real.pi * Y * a) * (Cs * B) :=
        mul_le_mul_of_nonneg_left hT (by positivity)
    _ = Kτ * Cs * (4 * C1) * (X ^ (ε / 4) * ((K0 : ℝ) * N1 * N1) ^ (ε / 4)) *
          (((K0 : ℝ) ^ 2 + K0 * N1 * N1) / (2 * Real.pi * Y * a)) := by
        simp only [B]; ring
    _ ≤ Kτ * Cs * (4 * C1) * (X ^ (ε / 4) * X ^ (3 * (ε / 4))) *
          (64 * Real.pi * (N * Y + N ^ 2)) := by
        gcongr
    _ = _ := by rw [hXe]; ring

end Goldbach1745928.V7.Spectral
