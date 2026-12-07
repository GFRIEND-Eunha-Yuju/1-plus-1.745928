import Goldbach1745928.V7.Transfer.LargeCoreDefs
import Goldbach1745928.RoughConvolution

/-!
# V7 §3.7: proof of `wErr_lam_expand`

The Heath-Brown identity of order three on a rough `Λ`-slot, with each rough factor
split into its dyadic pieces `facAF z Y (s, r)`, `r ≤ K`. Everything is an identity of
arithmetic functions on `[0, 2^K]`, which is all that `wErr N` sees when `N ≤ 2^K`.
-/

open Finset
open scoped Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction

namespace HBExpand

/-- Agreement of two arithmetic functions on `[0, X]`. -/
def EqOn (X : ℕ) (f g : ArithmeticFunction ℝ) : Prop := ∀ n ≤ X, f n = g n

theorem EqOn.mul {X : ℕ} {f f' g g' : ArithmeticFunction ℝ} (hf : EqOn X f f')
    (hg : EqOn X g g') : EqOn X (f * g) (f' * g') := by
  intro n hn
  rw [mul_apply, mul_apply]
  refine sum_congr rfl fun ab hab => ?_
  have h1 : ab.1 ≤ n := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hab)
  have h2 : ab.2 ≤ n := Nat.divisor_le (Nat.snd_mem_divisors_of_mem_antidiagonal hab)
  rw [hf _ (h1.trans hn), hg _ (h2.trans hn)]

theorem EqOn.prod {X : ℕ} {ι : Type*} (s : Finset ι) {f f' : ι → ArithmeticFunction ℝ}
    (h : ∀ i, EqOn X (f i) (f' i)) : EqOn X (∏ i ∈ s, f i) (∏ i ∈ s, f' i) := by
  induction s using Finset.induction_on with
  | empty => intro n _; simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (h a).mul ih

theorem afSum_apply {ι : Type*} (s : Finset ι) (f : ι → ArithmeticFunction ℝ) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ArithmeticFunction.add_apply, ih]

/-- The full rough factor of a slot kind. -/
noncomputable def G (z : ℝ) (Y : ℕ) : SlotKind → ArithmeticFunction ℝ
  | .one => HeathBrown.roughRestrict z (ζ : ArithmeticFunction ℝ)
  | .mob => HeathBrown.roughRestrict z (HeathBrown.mobiusCut Y)
  | .log => HeathBrown.roughRestrict z ArithmeticFunction.log

theorem sum_dy_indicator {K n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 2 ^ K) :
    ∑ r ∈ range (K + 1), (if n ∈ dy r then (1 : ℝ) else 0) = 1 := by
  have := sum_Ioc_dyadic K (fun q => if q = n then (1 : ℝ) else 0)
  simp only [sum_ite_eq', mem_Ioc] at this
  rw [if_pos ⟨h1, h2⟩] at this
  exact this.symm

theorem G_eqOn (z : ℝ) (Y K : ℕ) (s : SlotKind) :
    EqOn (2 ^ K) (G z Y s) (∑ r ∈ range (K + 1), facAF z Y (s, r)) := by
  intro n hn
  rw [afSum_apply]
  simp only [facAF_apply]
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    have : ∀ r, (0 : ℕ) ∉ dy r := by intro r; rw [dy_eq]; simp
    simp [this]
  have key : ∀ r, (if n ∈ dy r ∧ HeathBrown.Rough z n ∧ (s = SlotKind.mob → n ≤ Y) then
      s.raw n else 0) = (if n ∈ dy r then (1 : ℝ) else 0) *
        (if HeathBrown.Rough z n ∧ (s = SlotKind.mob → n ≤ Y) then s.raw n else 0) := by
    intro r
    by_cases hr : n ∈ dy r <;> simp [hr]
  simp only [key, ← sum_mul, sum_dy_indicator h0 hn, one_mul]
  have hmc : HeathBrown.mobiusCut Y n = if n ≤ Y then (μ n : ℝ) else 0 := by
    simp [HeathBrown.mobiusCut]
  cases s
  · simp [G, HeathBrown.roughRestrict_apply, SlotKind.raw, Nat.pos_iff_ne_zero.mp h0]
  · rw [G, HeathBrown.roughRestrict_apply, hmc]
    by_cases hr : HeathBrown.Rough z n <;> by_cases hY : n ≤ Y <;> simp [hr, hY, SlotKind.raw]
  · simp [G, HeathBrown.roughRestrict_apply, SlotKind.raw]

/-- The product of the full rough factors of a kind list. -/
noncomputable def prodG (z : ℝ) (Y : ℕ) (ks : List SlotKind) : ArithmeticFunction ℝ :=
  ∏ i : Fin ks.length, G z Y (ks.get i)

theorem prodFac_ofFn (z : ℝ) (Y : ℕ) (ks : List SlotKind) (r : Fin ks.length → ℕ) :
    prodFac z Y (List.ofFn fun v => (ks.get v, r v)) = ∏ v, facAF z Y (ks.get v, r v) := by
  rw [prodFac, List.map_ofFn, List.prod_ofFn]
  rfl

theorem prodG_eqOn (z : ℝ) (Y K : ℕ) (ks : List SlotKind) :
    EqOn (2 ^ K) (prodG z Y ks)
      (∑ r ∈ Fintype.piFinset (fun _ : Fin ks.length => range (K + 1)),
        prodFac z Y (List.ofFn fun v => (ks.get v, r v))) := by
  have h := EqOn.prod (X := 2 ^ K) univ (fun i : Fin ks.length => G_eqOn z Y K (ks.get i))
  simp only [prod_univ_sum] at h
  simp only [prodFac_ofFn]
  exact h

theorem prodG_nil (z : ℝ) (Y : ℕ) : prodG z Y [] = 1 := by simp [prodG]

theorem prodG_cons (z : ℝ) (Y : ℕ) (s : SlotKind) (ks : List SlotKind) :
    prodG z Y (s :: ks) = G z Y s * prodG z Y ks := by
  unfold prodG
  exact Fin.prod_univ_succ (fun i : Fin (ks.length + 1) => G z Y ((s :: ks).get i))

theorem lt_hbY_cube (lo : ℕ) : 2 * lo + 1 < (hbY lo + 1) ^ 3 := by
  have hX : (0 : ℝ) ≤ ((2 * lo + 1 : ℕ) : ℝ) := by positivity
  have hc : ((2 * lo + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ) < (hbY lo : ℝ) + 1 := Nat.lt_floor_add_one _
  have hcube : (((2 * lo + 1 : ℕ) : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = ((2 * lo + 1 : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
    norm_num
  have hh := pow_lt_pow_left₀ hc (Real.rpow_nonneg hX _) (by norm_num : (3 : ℕ) ≠ 0)
  rw [hcube] at hh
  exact_mod_cast hh

theorem rough_vonMangoldt_eq (z : ℝ) {lo a : ℕ} (ha : a ≤ 2 * lo + 1) :
    HeathBrown.roughPart z (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) a =
      ∑ j ∈ Icc 1 3, hbCoef j * prodG z (hbY lo) (hbKinds j) a := by
  have h := HeathBrown.order_three_on_rough_support (Y := hbY lo) (n := a)
    (lt_of_le_of_lt ha (lt_hbY_cube lo)) z
  simp only at h
  have e : Icc 1 3 = {1, 2, 3} := by decide
  rw [e, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  have h1 : prodG z (hbY lo) (hbKinds 1) =
      HeathBrown.roughRestrict z (HeathBrown.mobiusCut (hbY lo)) *
        HeathBrown.roughRestrict z ArithmeticFunction.log := by
    simp only [hbKinds, prodG_cons, prodG_nil, G]; ring
  have h2 : prodG z (hbY lo) (hbKinds 2) =
      HeathBrown.roughRestrict z (HeathBrown.mobiusCut (hbY lo)) ^ 2 *
        HeathBrown.roughRestrict z (ζ : ArithmeticFunction ℝ) *
        HeathBrown.roughRestrict z ArithmeticFunction.log := by
    simp only [hbKinds, prodG_cons, prodG_nil, G]; ring
  have h3 : prodG z (hbY lo) (hbKinds 3) =
      HeathBrown.roughRestrict z (HeathBrown.mobiusCut (hbY lo)) ^ 3 *
        HeathBrown.roughRestrict z (ζ : ArithmeticFunction ℝ) ^ 2 *
        HeathBrown.roughRestrict z ArithmeticFunction.log := by
    simp only [hbKinds, prodG_cons, prodG_nil, G]; ring
  rw [h1, h2, h3, show hbCoef 1 = 3 from rfl, show hbCoef 2 = -3 from rfl,
    show hbCoef 3 = 1 from rfl]
  show HeathBrown.roughRestrict z (ArithmeticFunction.vonMangoldt : ArithmeticFunction ℝ) a = _
  rw [h]
  ring

theorem wErr_lincomb {N Q : ℕ} (c : ℕ → ℝ) {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (f : ArithmeticFunction ℝ) (F : ι → ArithmeticFunction ℝ)
    (h : ∀ n < N, f n = ∑ i ∈ s, a i * F i n) :
    wErr N Q c f = ∑ i ∈ s, a i * wErr N Q c (F i) := by
  unfold wErr
  have e1 : ∀ d ∈ Icc 1 Q, c d * ∑ n ∈ range N, f n * kern N d n =
      ∑ i ∈ s, a i * (c d * ∑ n ∈ range N, F i n * kern N d n) := by
    intro d _
    rw [sum_congr rfl fun n hn => by rw [h n (mem_range.mp hn)]]
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun n _ => by ring
  rw [sum_congr rfl e1, sum_comm]
  simp only [mul_sum]

theorem lam_mul_eq (z : ℝ) {lo t K : ℕ} (ht : t ≤ 2 * lo + 1) (g : ArithmeticFunction ℝ)
    {n : ℕ} (hn : n ≤ 2 ^ K) :
    (lamAF z lo t * g) n = ∑ j ∈ Icc 1 3, hbCoef j *
      ((∑ r ∈ Fintype.piFinset (fun _ : Fin (hbKinds j).length => range (K + 1)),
        cutAF lo t (prodFac z (hbY lo) (hbList j r))) * g) n := by
  have hpt : ∀ a ≤ 2 ^ K, lamAF z lo t a = ∑ j ∈ Icc 1 3, hbCoef j *
      (∑ r ∈ Fintype.piFinset (fun _ : Fin (hbKinds j).length => range (K + 1)),
        cutAF lo t (prodFac z (hbY lo) (hbList j r))) a := by
    intro a ha
    rw [lamAF, cutAF_apply]
    simp only [afSum_apply, cutAF_apply]
    split_ifs with hc
    · rw [rough_vonMangoldt_eq z (by omega : a ≤ 2 * lo + 1)]
      refine sum_congr rfl fun j _ => ?_
      rw [prodG_eqOn z (hbY lo) K (hbKinds j) a ha, afSum_apply]
      rfl
    · simp
  rw [mul_apply]
  simp only [mul_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ab hab => ?_
  have h1 : ab.1 ≤ n := Nat.divisor_le (Nat.fst_mem_divisors_of_mem_antidiagonal hab)
  rw [hpt _ (h1.trans hn), sum_mul]
  refine sum_congr rfl fun j _ => by ring

end HBExpand

open HBExpand in
theorem wErr_lam_expand_proved {N Q : ℕ} (c : ℕ → ℝ) (z : ℝ) {lo t K : ℕ} (_hlo : 1 ≤ lo)
    (ht : t ≤ 2 * lo + 1) (hK : N ≤ 2 ^ K) (g : ArithmeticFunction ℝ) :
    wErr N Q c (lamAF z lo t * g) =
      ∑ j ∈ Icc 1 3, hbCoef j *
        ∑ r ∈ Fintype.piFinset (fun _ : Fin (hbKinds j).length => range (K + 1)),
          wErr N Q c (cutAF lo t (prodFac z (hbY lo) (hbList j r)) * g) := by
  rw [wErr_lincomb c (Icc 1 3) hbCoef _ _
    (fun n hn => lam_mul_eq z ht g (K := K) (by omega))]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul, wErr_sum]

end Goldbach1745928.V7.Transfer
