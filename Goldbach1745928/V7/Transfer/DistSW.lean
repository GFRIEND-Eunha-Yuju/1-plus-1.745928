import Goldbach1745928.V7.Lichtman.Prop52Statement
import MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryPrimeSWUniform

/-!
# V7 (aux-sw): Siegel–Walfisz for a prime slot, in Lichtman's form

`slotAlpha lo hi = 1_{p prime, lo ≤ p < hi}` with `hi ≤ 2 lo + 1` is supported in the
dyadic range `n ∼ lo - 1/2` (the only integer of `[lo, 2lo]` outside is the even `2lo`),
and satisfies `SiegelWalfiszAt` with divisor exponent `1` and one constant function `K`,
uniformly in `lo, hi` (goldbach-lean `primeSW_uniform_eventually`).
-/

open Finset Filter

namespace Goldbach1745928.V7.Transfer

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Goldbach1745928.V7.Lichtman

/-- The prime indicator of a slot `[lo, hi)`. -/
noncomputable def slotAlpha (lo hi : ℕ) (n : ℕ) : ℂ :=
  if n.Prime ∧ lo ≤ n ∧ n < hi then 1 else 0

theorem dyadic_slot (lo : ℕ) (hlo : 1 ≤ lo) :
    dyadic ((lo : ℝ) - 1 / 2) = Ioc (lo - 1) (2 * lo - 1) := by
  unfold dyadic
  have h1 : ⌊(lo : ℝ) - 1 / 2⌋₊ = lo - 1 := by
    have : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
    rw [Nat.floor_eq_iff (by linarith)]
    rw [Nat.cast_sub hlo]; push_cast; constructor <;> linarith
  have h2 : ⌊2 * ((lo : ℝ) - 1 / 2)⌋₊ = 2 * lo - 1 := by
    rw [show 2 * ((lo : ℝ) - 1 / 2) = ((2 * lo - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, Nat.floor_natCast]
  rw [h1, h2]

/-- The real slot end `v = max (lo-1) (min (hi-1) (2lo-1))`. -/
def slotTop (lo hi : ℕ) : ℕ := max (lo - 1) (min (hi - 1) (2 * lo - 1))

theorem slotAlpha_sum {lo hi : ℕ} (hlo : 2 ≤ lo) (P : ℕ → Prop)
    [DecidablePred P] :
    ∑ n ∈ dyadic ((lo : ℝ) - 1 / 2) with P n, slotAlpha lo hi n =
      (((∑ n ∈ primeSWInterval ((lo - 1 : ℕ) : ℝ) (slotTop lo hi : ℝ),
        if P n then primeSWBeta n else 0 : ℝ)) : ℂ) := by
  rw [dyadic_slot lo (by omega), Finset.sum_filter]
  unfold primeSWInterval
  rw [Nat.floor_natCast, Nat.floor_natCast]
  push_cast
  have hsub : Ioc (lo - 1) (slotTop lo hi) ⊆ Ioc (lo - 1) (2 * lo - 1) :=
    Finset.Ioc_subset_Ioc le_rfl (max_le (by omega) (min_le_right _ _))
  rw [← Finset.sum_subset hsub ?_]
  · refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Ioc, slotTop] at hn
    unfold slotAlpha primeSWBeta
    by_cases hp : n.Prime <;> by_cases hP : P n <;> simp [hp, hP] ; omega
  · intro n hn hn'
    simp only [Finset.mem_Ioc, slotTop] at hn hn'
    unfold slotAlpha
    have : ¬ (n.Prime ∧ lo ≤ n ∧ n < hi) := by
      rintro ⟨hp, h1, h2⟩
      apply hn' ⟨hn.1, ?_⟩
      by_cases hn2 : n = 2 * lo
      · exfalso; subst hn2; exact (Nat.not_prime_mul (by omega) (by omega)) hp
      · omega
    simp [this]

theorem abs_primeSW_disc_le (S : Finset ℕ) (d h b : ℕ) :
    |betaCoprimeAPDiscrepancy S primeSWBeta d h b| ≤ 2 * S.card := by
  unfold betaCoprimeAPDiscrepancy coprimeMass
  have hb : ∀ n, 0 ≤ primeSWBeta n ∧ primeSWBeta n ≤ 1 := fun n => by
    unfold primeSWBeta; split_ifs <;> norm_num
  have h1 : ∀ (Pr : ℕ → Prop) [DecidablePred Pr],
      0 ≤ ∑ n ∈ S, (if Pr n then primeSWBeta n else 0) ∧
        ∑ n ∈ S, (if Pr n then primeSWBeta n else 0) ≤ S.card := fun Pr _ => by
    constructor
    · exact Finset.sum_nonneg fun n _ => by split_ifs <;> simp [(hb n).1]
    · calc _ ≤ ∑ n ∈ S, (1 : ℝ) := Finset.sum_le_sum fun n _ => by
              split_ifs <;> simp [(hb n).2]
        _ = S.card := by simp
  obtain ⟨a1, a2⟩ := h1 (fun n => n.Coprime h ∧ Nat.ModEq d n b)
  obtain ⟨b1, b2⟩ := h1 (fun n => n.Coprime (d * h))
  have hφ : (0 : ℝ) ≤ d.totient := Nat.cast_nonneg _
  have hq : (∑ n ∈ S, if n.Coprime (d * h) then primeSWBeta n else 0) / (d.totient : ℝ) ≤ S.card := by
    rcases Nat.eq_zero_or_pos d.totient with h0 | h0
    · rw [h0]; simp
    · have : (1 : ℝ) ≤ d.totient := by exact_mod_cast h0
      exact (div_le_self b1 this).trans b2
  have hq0 : 0 ≤ (∑ n ∈ S, if n.Coprime (d * h) then primeSWBeta n else 0) / (d.totient : ℝ) :=
    div_nonneg b1 hφ
  rw [abs_le]; constructor <;> linarith

end Goldbach1745928.V7.Transfer

namespace Goldbach1745928.V7.Transfer

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Goldbach1745928.V7.Lichtman

theorem slotAlpha_disc_eq {lo hi : ℕ} (hlo : 2 ≤ lo) (d q c : ℕ) :
    (∑ n ∈ dyadic ((lo : ℝ) - 1 / 2) with (n ≡ c [MOD q] ∧ n.Coprime d), slotAlpha lo hi n) -
        (1 / (q.totient : ℂ)) *
          ∑ n ∈ dyadic ((lo : ℝ) - 1 / 2) with n.Coprime (d * q), slotAlpha lo hi n =
      ((betaCoprimeAPDiscrepancy (primeSWInterval ((lo - 1 : ℕ) : ℝ) (slotTop lo hi : ℝ))
        primeSWBeta q d c : ℝ) : ℂ) := by
  rw [slotAlpha_sum hlo, slotAlpha_sum hlo]
  unfold betaCoprimeAPDiscrepancy coprimeMass
  push_cast
  rw [mul_comm d q]
  have e : ∀ n, (n ≡ c [MOD q] ∧ n.Coprime d) ↔ (n.Coprime d ∧ Nat.ModEq q n c) :=
    fun n => and_comm
  simp only [e]
  ring

/-- **(aux-sw) for a prime slot**: one `K` for all slots `[lo, hi)`, `hi ≤ 2lo + 1`. -/
theorem slotAlpha_SW : ∃ K : ℝ → ℝ, ∀ lo hi : ℕ, 2 ≤ lo →
    SiegelWalfiszAt (slotAlpha lo hi) ((lo : ℝ) - 1 / 2) 1 K := by
  have key : ∀ A : ℝ, ∃ KA : ℝ, 1 < A → ∀ lo hi : ℕ, 2 ≤ lo → ∀ d q c : ℕ, 1 ≤ d → 1 ≤ q →
      c.Coprime q →
      |betaCoprimeAPDiscrepancy (primeSWInterval ((lo - 1 : ℕ) : ℝ) (slotTop lo hi : ℝ))
        primeSWBeta q d c| ≤
        KA * ((lo : ℝ) - 1 / 2) * (d.divisors.card : ℝ) ^ 1 / Real.log ((lo : ℝ) - 1 / 2) ^ A := by
    intro A
    obtain ⟨C, hC, hev⟩ := primeSW_uniform_eventually ⌈A⌉₊
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hev
    set T : ℝ := N₁ + 3 + Real.exp 1 with hT
    have hTe : Real.exp 1 ≤ T := by have : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _; linarith
    have hT1 : 1 ≤ Real.log T := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hTe
    refine ⟨max (4 * C) (4 * Real.log T ^ A), fun hA lo hi hlo d q c hd hq hc => ?_⟩
    set U : ℝ := (lo : ℝ) - 1 / 2 with hU
    have hlo' : (2 : ℝ) ≤ lo := by exact_mod_cast hlo
    have hU1 : 1 < U := by linarith
    have hlogU : 0 < Real.log U := Real.log_pos hU1
    have hτ : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
    have hLA : 0 < Real.log U ^ A := Real.rpow_pos_of_pos hlogU _
    rw [pow_one]
    by_cases hbig : T ≤ lo
    · -- large slot: goldbach-lean uniform prime SW at `N' = 2lo - 1 = 2U`
      have hN' : N₁ ≤ 2 * lo - 1 := by
        have : (N₁ : ℝ) + 3 ≤ lo := by linarith [Real.exp_pos 1]
        have : N₁ + 3 ≤ lo := by exact_mod_cast this
        omega
      have hlo3 : 3 ≤ lo := by
        have : (3 : ℝ) ≤ lo := by have : (0 : ℝ) ≤ N₁ := Nat.cast_nonneg _; linarith [Real.exp_pos 1]
        exact_mod_cast this
      have h := hN₁ (2 * lo - 1) hN' ((lo - 1 : ℕ) : ℝ) (slotTop lo hi : ℝ)
        (by exact_mod_cast (le_max_left _ _ : lo - 1 ≤ slotTop lo hi))
        (by rw [Nat.floor_natCast]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (by rw [Nat.floor_natCast]; exact Finset.mem_Icc.mpr
              ⟨by unfold slotTop; omega, by unfold slotTop; omega⟩)
        q d hq hd c hc
      rw [fouvryTau_two] at h
      have hN'U : (((2 * lo - 1 : ℕ)) : ℝ) = 2 * U := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hN'U] at h
      have hUe : Real.exp 1 ≤ U := by linarith
      have hlU1 : 1 ≤ Real.log U := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hUe
      have hl2 : Real.log U ≤ Real.log (2 * U) := Real.log_le_log (by linarith) (by linarith)
      have hpowA : Real.log U ^ A ≤ Real.log (2 * U) ^ (⌈A⌉₊ : ℕ) := by
        rw [← Real.rpow_natCast]
        calc Real.log U ^ A ≤ Real.log U ^ ((⌈A⌉₊ : ℕ) : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hlU1 (Nat.le_ceil A)
          _ ≤ _ := Real.rpow_le_rpow (by linarith) hl2 (by positivity)
      have hl2pos : 0 < Real.log (2 * U) ^ (⌈A⌉₊ : ℕ) := pow_pos (by linarith) _
      refine h.trans ?_
      rw [div_le_div_iff₀ hl2pos hLA]
      have hK : 4 * C ≤ max (4 * C) (4 * Real.log T ^ A) := le_max_left _ _
      have hpos : 0 ≤ U * (d.divisors.card : ℝ) * Real.log (2 * U) ^ (⌈A⌉₊ : ℕ) := by
        have : 0 ≤ U := by linarith
        have : 0 ≤ (d.divisors.card : ℝ) := by linarith
        positivity
      calc C * (2 * U) * (d.divisors.card : ℝ) * Real.log U ^ A
          ≤ C * (2 * U) * (d.divisors.card : ℝ) * Real.log (2 * U) ^ (⌈A⌉₊ : ℕ) := by gcongr
        _ ≤ max (4 * C) (4 * Real.log T ^ A) * U * (d.divisors.card : ℝ) *
              Real.log (2 * U) ^ (⌈A⌉₊ : ℕ) := by
            have := mul_le_mul_of_nonneg_right hK hpos
            nlinarith
    · -- small slot: trivial bound
      push Not at hbig
      have hcard : ((primeSWInterval ((lo - 1 : ℕ) : ℝ) (slotTop lo hi : ℝ)).card : ℝ) ≤ 2 * U := by
        unfold primeSWInterval
        rw [Nat.floor_natCast, Nat.floor_natCast, Nat.card_Ioc]
        have : slotTop lo hi - (lo - 1) ≤ lo := by unfold slotTop; omega
        have : ((slotTop lo hi - (lo - 1) : ℕ) : ℝ) ≤ lo := by exact_mod_cast this
        linarith
      refine (abs_primeSW_disc_le _ _ _ _).trans ?_
      rw [le_div_iff₀ hLA]
      have hlUT : Real.log U ^ A ≤ Real.log T ^ A :=
        Real.rpow_le_rpow hlogU.le (Real.log_le_log (by linarith) (by linarith)) (by linarith)
      have hT1A : 1 ≤ Real.log T ^ A := Real.one_le_rpow hT1 (by linarith)
      have hK : 4 * Real.log T ^ A ≤ max (4 * C) (4 * Real.log T ^ A) := le_max_right _ _
      calc 2 * ((primeSWInterval ((lo - 1 : ℕ) : ℝ) (slotTop lo hi : ℝ)).card : ℝ) *
            Real.log U ^ A ≤ 4 * U * Real.log T ^ A := by nlinarith
        _ ≤ max (4 * C) (4 * Real.log T ^ A) * U * 1 := by nlinarith
        _ ≤ max (4 * C) (4 * Real.log T ^ A) * U * (d.divisors.card : ℝ) := by
            have : 0 ≤ max (4 * C) (4 * Real.log T ^ A) * U := by
              have : 0 ≤ 4 * Real.log T ^ A := by positivity
              nlinarith
            exact mul_le_mul_of_nonneg_left hτ this
  choose K hK using key
  refine ⟨K, fun lo hi hlo A hA d q c hd hq hc => ?_⟩
  rw [slotAlpha_disc_eq hlo, Complex.norm_real, Real.norm_eq_abs]
  exact hK A hA lo hi hlo d q c hd hq hc

end Goldbach1745928.V7.Transfer
