import Goldbach1745928.V7.Spectral.CompDecay
import Goldbach1745928.V7.Spectral.CompPoisson
import Goldbach1745928.V7.Spectral.CompZero
import Goldbach1745928.V7.Spectral.CompNumerics

/-!
# Completion step: assembly lemmas (owner: yuju)

`quintSum = zeroPart + mainPart H + tailPart H` (Poisson in `d`), the regrouping of
`mainPart` into dyadic `quintDual` blocks, and the per-modulus tail bound.
-/
noncomputable section
open Complex Finset
namespace Goldbach1745928.V7.Spectral
namespace Compl

lemma innerD_eq_zero_of_not_coprime (a : ℤ) (D : ℝ) (g : (Fin 5 → ℝ) → ℂ) (c n r s : ℕ)
    (h : ¬ Nat.Coprime c r) : innerD a D g c n r s = 0 := by
  unfold innerD
  rw [Finset.sum_eq_zero]
  intro d hd
  exfalso
  simp only [Finset.mem_filter, one_mul] at hd
  exact h (Nat.Coprime.symm (Nat.Coprime.coprime_dvd_left (dvd_mul_right r d)
    (Nat.Coprime.coprime_dvd_right (dvd_mul_left c s) hd.2)))

theorem quintSum_eq (a : ℤ) (C D N R S : ℝ) (b : ℕ → ℕ → ℕ → ℂ) (g : (Fin 5 → ℝ) → ℂ) :
    quintSum a 1 0 0 C D N R S b g =
      ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
        ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, b n r s *
          ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => Nat.Coprime c r),
            innerD a D g c n r s := by
  unfold quintSum
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => sum_congr rfl fun n _ => ?_
  congr 1
  simp only [Nat.mod_one, Finset.filter_true, true_and]
  rw [Finset.sum_filter]
  refine sum_congr rfl fun c _ => ?_
  split_ifs with h
  · rfl
  · exact innerD_eq_zero_of_not_coprime a D g c n r s h


/-- Tail of the Poisson expansion, frequencies `m > H`. -/
def tailC (a : ℤ) (g : (Fin 5 → ℝ) → ℂ) (c n r s H : ℕ) : ℂ :=
  ∑' m : ℕ, mTerm a g c n r s (m + 1 + H)

lemma sum_range_shift (f : ℕ → ℂ) (H : ℕ) :
    ∑ m ∈ range H, f (m + 1) = ∑ m ∈ Icc 1 H, f m := by
  induction H with
  | zero => simp
  | succ H ih => rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]

lemma innerD_split (a : ℤ) (D : ℝ) (g : (Fin 5 → ℝ) → ℂ) (c n r s : ℕ)
    (h : HasSum (fun m : ℕ => mTerm a g c n r s (m + 1))
      (innerD a D g c n r s - zeroC a g c n r s)) (H : ℕ) :
    innerD a D g c n r s = zeroC a g c n r s + ∑ m ∈ Icc 1 H, mTerm a g c n r s m +
      tailC a g c n r s H := by
  have h2 := h.summable.sum_add_tsum_nat_add H
  rw [h.tsum_eq, sum_range_shift (mTerm a g c n r s)] at h2
  unfold tailC
  have e : (fun i => mTerm a g c n r s (i + H + 1)) = fun m => mTerm a g c n r s (m + 1 + H) := by
    funext m; congr 1; omega
  rw [e] at h2
  rw [add_assoc, h2]; ring

lemma dual_summable {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (hD : 1 ≤ D) (hε0 : ε0 ≤ 1) (c n r s : ℕ)
    (hc : 0 < c) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) :
    Summable (fun m : ℕ => ‖dualWeight g 1 c m n r s‖ + ‖dualWeight g (-1) c m n r s‖) := by
  rw [← summable_nat_add_iff 1]
  set K : ℝ := B (Pi.single 1 2) * D ^ (1 - ((2 : ℕ) : ℝ) * (1 - ε0)) *
    ((s : ℝ) * c / (2 * Real.pi)) ^ 2 / ((s : ℝ) * c)
  have hb : ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) → ∀ m : ℕ,
      ‖dualWeight g sgn c (m + 1) n r s‖ ≤ K * (1 / ((m : ℝ) + 1) ^ 2) := by
    intro sgn hsgn m
    have := dualWeight_bound hg hD hε0 2 sgn hsgn c (m + 1) n r s hc (Nat.succ_pos m) hn hr hs
    refine this.trans (le_of_eq ?_)
    simp only [K]; push_cast; field_simp
  refine Summable.of_nonneg_of_le (fun m => by positivity)
    (fun m => add_le_add (hb 1 (Or.inl rfl) m) (hb (-1) (Or.inr rfl) m)) ?_
  refine Summable.add ?_ ?_ <;> refine Summable.mul_left K ?_ <;>
  · have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    simpa using this

lemma norm_mTerm_le {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (hD : 1 ≤ D) (hε0 : ε0 ≤ 1) (a : ℤ) (k : ℕ) (c n r s m : ℕ)
    (hc : 0 < c) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) :
    ‖mTerm a g c n r s m‖ ≤
      2 * (B (Pi.single 1 k) * D ^ (1 - (k : ℝ) * (1 - ε0)) *
        ((s : ℝ) * c / (2 * Real.pi * m)) ^ k) := by
  have hq : (0 : ℝ) < (s : ℝ) * c := by positivity
  have one : ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) →
      ‖dualWeight g sgn c m n r s *
        kloosterman ((m * invMod r (s * c) : ℕ) : ℤ) (sgn * a * n) (s * c)‖ ≤
      B (Pi.single 1 k) * D ^ (1 - (k : ℝ) * (1 - ε0)) *
        ((s : ℝ) * c / (2 * Real.pi * m)) ^ k := by
    intro sgn hsgn
    rw [norm_mul]
    have h1 := dualWeight_bound hg hD hε0 k sgn hsgn c m n r s hc hm hn hr hs
    have h2 := Kl.kl_triv ((m * invMod r (s * c) : ℕ) : ℤ) (sgn * a * n) (s * c)
    push_cast at h2
    calc _ ≤ (B (Pi.single 1 k) * D ^ (1 - (k : ℝ) * (1 - ε0)) *
          ((s : ℝ) * c / (2 * Real.pi * m)) ^ k / ((s : ℝ) * c)) * ((s : ℝ) * c) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = _ := by field_simp
  unfold mTerm
  rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  refine (norm_add_le _ _).trans ?_
  linarith [one 1 (Or.inl rfl), one (-1) (Or.inr rfl)]

/-- Tail bound: for frequencies `m > H` with `sc/(2πm) ≤ ρ`. -/
lemma tail_le {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (hD : 1 ≤ D) (hε0 : ε0 ≤ 1) (a : ℤ) (k : ℕ) (hk : 2 ≤ k) (c n r s : ℕ)
    (hc : 0 < c) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) (H : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hHρ : ∀ m : ℕ, H < m → (s : ℝ) * c / (2 * Real.pi * m) ≤ ρ)
    (hsum : Summable (fun m : ℕ => mTerm a g c n r s (m + 1 + H))) :
    ‖tailC a g c n r s H‖ ≤
      4 * (B (Pi.single 1 k) * D ^ (1 - (k : ℝ) * (1 - ε0)) * ρ ^ (k - 2) *
        ((s : ℝ) * c) ^ 2) := by
  set K := B (Pi.single 1 k) * D ^ (1 - (k : ℝ) * (1 - ε0))
  have hB : 0 ≤ B (Pi.single 1 k) := by
    have := hg.2.2.2 (Pi.single 1 k) (fun _ => 1) (fun _ => one_pos)
    simp at this; exact (norm_nonneg _).trans this
  have hK : 0 ≤ K := by positivity
  have hq : (0 : ℝ) ≤ (s : ℝ) * c := by positivity
  have bnd : ∀ m : ℕ, ‖mTerm a g c n r s (m + 1 + H)‖ ≤
      2 * K * ρ ^ (k - 2) * ((s : ℝ) * c) ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := by
    intro m
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    refine (norm_mTerm_le hg hD hε0 a k c n r s (m + 1 + H) hc (by omega) hn hr hs).trans ?_
    set x := (s : ℝ) * c / (2 * Real.pi * ((m + 1 + H : ℕ) : ℝ))
    have hx0 : 0 ≤ x := by positivity
    have hxρ : x ≤ ρ := hHρ _ (by omega)
    have hx2 : x ^ 2 ≤ ((s : ℝ) * c) ^ 2 * (1 / ((m : ℝ) + 1) ^ 2) := by
      have hmm : (m : ℝ) + 1 ≤ 2 * Real.pi * ((m + 1 + H : ℕ) : ℝ) := by
        push_cast; nlinarith [Real.pi_gt_three, (Nat.cast_nonneg H : (0:ℝ) ≤ H)]
      simp only [x, div_pow, one_div, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hm.le hmm 2)
    have : x ^ k = x ^ (k - 2) * x ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [this]
    have h3 : x ^ (k - 2) ≤ ρ ^ (k - 2) := pow_le_pow_left₀ hx0 hxρ _
    calc 2 * (K * (x ^ (k - 2) * x ^ 2)) ≤
        2 * (K * (ρ ^ (k - 2) * (((s : ℝ) * c) ^ 2 * (1 / ((m : ℝ) + 1) ^ 2)))) := by
          gcongr
      _ = _ := by ring
  have hz : HasSum (fun m : ℕ => 1 / ((m : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using this
  have hz' := hz.mul_left (2 * K * ρ ^ (k - 2) * ((s : ℝ) * c) ^ 2)
  unfold tailC
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  refine (hsum.norm.tsum_le_tsum bnd hz'.summable).trans ?_
  rw [hz'.tsum_eq]
  have hpi : Real.pi ^ 2 / 6 ≤ 2 := by
    have h1 := Real.pi_lt_d2; have h2 := Real.pi_pos; nlinarith
  have : 0 ≤ 2 * K * ρ ^ (k - 2) * ((s : ℝ) * c) ^ 2 := by positivity
  nlinarith

lemma dyadic_pow (i : ℕ) : dyadic ((2 : ℝ) ^ i / 2) = Finset.Ioc (2 ^ i / 2) (2 ^ i) := by
  unfold dyadic
  have h2 : ⌊2 * ((2 : ℝ) ^ i / 2)⌋₊ = 2 ^ i := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact_mod_cast Nat.floor_natCast (2 ^ i)
  have h1 : ⌊(2 : ℝ) ^ i / 2⌋₊ = 2 ^ i / 2 := by
    have := Nat.floor_div_eq_div (K := ℝ) (2 ^ i) 2
    push_cast at this; exact this
  rw [h1, h2]

lemma sum_blocks (f : ℕ → ℂ) (L : ℕ) :
    ∑ i ∈ range L, ∑ m ∈ dyadic ((2 : ℝ) ^ i / 2), f m = ∑ m ∈ Icc 1 (2 ^ L / 2), f m := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ, ih, dyadic_pow]
    have e1 : Icc 1 (2 ^ L / 2) = Ioc 0 (2 ^ L / 2) := by ext; simp; omega
    have e2 : Icc 1 (2 ^ (L + 1) / 2) = Ioc 0 (2 ^ L) := by
      ext; simp [pow_succ]; omega
    rw [e1, e2, Finset.sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.div_le_self _ _)]

/-- Frequencies `1 ≤ m ≤ H`. -/
def mainPart (a : ℤ) (C N R S : ℝ) (b : ℕ → ℕ → ℕ → ℂ) (g : (Fin 5 → ℝ) → ℂ) (H : ℕ) : ℂ :=
  ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, b n r s *
      ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => Nat.Coprime c r),
        ∑ m ∈ Icc 1 H, mTerm a g c n r s m

lemma mainPart_eq (a : ℤ) (C N R S : ℝ) (b : ℕ → ℕ → ℕ → ℂ) (g : (Fin 5 → ℝ) → ℂ) (L : ℕ) :
    mainPart a C N R S b g (2 ^ L / 2) =
      ∑ sgn ∈ ({1, -1} : Finset ℤ), ∑ i ∈ range L,
        quintDual sgn a C ((2 : ℝ) ^ i / 2) N R S b g := by
  unfold mainPart quintDual mTerm
  simp only [Finset.mul_sum]
  simp only [Finset.sum_comm (s := range L)]
  simp only [sum_blocks]
  simp only [Finset.sum_comm (s := Icc 1 (2 ^ L / 2))]
  simp only [Finset.sum_comm (s := ({1, -1} : Finset ℤ))]

lemma card_dyadic_le (R : ℝ) (hR : 0 ≤ R) : ((dyadic R).card : ℝ) ≤ R + 1 := by
  unfold dyadic
  rw [Nat.card_Ioc]
  have h1 := Nat.floor_le (by linarith : (0:ℝ) ≤ 2 * R)
  have h2 := Nat.lt_floor_add_one R
  have h3 : ⌊R⌋₊ ≤ ⌊2 * R⌋₊ := Nat.floor_le_floor (by linarith)
  rw [Nat.cast_sub h3]
  linarith

lemma sum_b_le (N R S : ℝ) (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 / 2 ≤ S)
    (b : ℕ → ℕ → ℕ → ℂ) (F : ℕ → ℕ → ℕ → ℝ) (F0 : ℝ)
    (_hF0 : ∀ n r s, 0 ≤ F n r s)
    (hF : ∀ r ∈ dyadic R, ∀ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
      ∀ n ∈ Finset.Icc 1 ⌊N⌋₊, F n r s ≤ F0)
    (hF00 : 0 ≤ F0) :
    ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖b n r s‖ * F n r s ≤
    F0 * Real.sqrt (6 * N * R * S) * Real.sqrt (bTildeNormSq b N R S 1) := by
  set T := (dyadic R ×ˢ dyadic S) ×ˢ Finset.Icc 1 ⌊N⌋₊
  have step1 : ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
      ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖b n r s‖ * F n r s ≤
      F0 * ∑ x ∈ T, ‖b x.2 x.1.1 x.1.2‖ := by
    rw [Finset.mul_sum, Finset.sum_product, Finset.sum_product]
    refine sum_le_sum fun r hr => ?_
    refine (sum_le_sum fun s hs => sum_le_sum fun n hn =>
      (mul_le_mul_of_nonneg_left (hF r hr s hs n hn) (norm_nonneg _))).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
      sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) hF00).trans ?_
    refine sum_le_sum fun s hs => sum_le_sum fun n hn => ?_
    simp only
    rw [mul_comm F0]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq T (fun x => ‖b x.2 x.1.1 x.1.2‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at cs
  have hcard : (T.card : ℝ) ≤ 6 * N * R * S := by
    simp only [T, Finset.card_product, Nat.cast_mul]
    have a1 := card_dyadic_le R (by linarith)
    have a2 := card_dyadic_le S (by linarith)
    have a3 : ((Finset.Icc 1 ⌊N⌋₊).card : ℝ) ≤ N := by
      rw [Nat.card_Icc]; simp; exact Nat.floor_le (by linarith)
    have : (0:ℝ) ≤ (dyadic R).card := Nat.cast_nonneg _
    have : (0:ℝ) ≤ (dyadic S).card := Nat.cast_nonneg _
    have : (0:ℝ) ≤ (Finset.Icc 1 ⌊N⌋₊).card := Nat.cast_nonneg _
    calc _ ≤ (R + 1) * (S + 1) * N := by gcongr
      _ ≤ 6 * N * R * S := by
        have : (R + 1) * (S + 1) ≤ 6 * R * S := by nlinarith
        nlinarith
  have sub : ∀ X : ℝ, dyadic X ⊆ Finset.Icc 1 ⌊2 * X⌋₊ := by
    intro X r hr; simp only [dyadic, Finset.mem_Ioc, Finset.mem_Icc] at hr ⊢; omega
  have hsq : ∑ x ∈ T, ‖b x.2 x.1.1 x.1.2‖ ^ 2 ≤ bTildeNormSq b N R S 1 := by
    unfold bTildeNormSq
    simp only [mul_one]
    rw [Finset.sum_product, Finset.sum_product]
    calc ∑ r ∈ dyadic R, ∑ s ∈ dyadic S, ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖b n r s‖ ^ 2
        ≤ ∑ r ∈ Finset.Icc 1 ⌊2 * R⌋₊, ∑ s ∈ Finset.Icc 1 ⌊2 * S⌋₊,
            ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, ‖b n r s‖ ^ 2 := by
          refine (sum_le_sum_of_subset_of_nonneg (sub R) (fun _ _ _ => by positivity)).trans ?_
          exact sum_le_sum fun r _ =>
            sum_le_sum_of_subset_of_nonneg (sub S) (fun _ _ _ => by positivity)
      _ = _ := by
          rw [Finset.sum_comm]
          refine (sum_congr rfl fun s _ => Finset.sum_comm).trans ?_
          rw [Finset.sum_comm]
          exact sum_congr rfl fun n _ => Finset.sum_comm
  have hT0 : 0 ≤ ∑ x ∈ T, ‖b x.2 x.1.1 x.1.2‖ := sum_nonneg fun _ _ => norm_nonneg _
  have key : ∑ x ∈ T, ‖b x.2 x.1.1 x.1.2‖ ≤
      Real.sqrt (6 * N * R * S) * Real.sqrt (bTildeNormSq b N R S 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.le_sqrt_of_sq_le
    have hb0 : 0 ≤ ∑ i ∈ T, ‖b i.2 i.1.1 i.1.2‖ ^ 2 := sum_nonneg fun _ _ => by positivity
    calc _ ≤ _ := cs
      _ ≤ bTildeNormSq b N R S 1 * (6 * N * R * S) := by
          apply mul_le_mul hsq hcard (Nat.cast_nonneg _) (hb0.trans hsq)
      _ = _ := by ring
  calc _ ≤ _ := step1
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left key hF00

lemma hasSum_at {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (hD : 1 ≤ D) (hε0 : ε0 ≤ 1) (a : ℤ) (c n r s : ℕ)
    (hc : 0 < c) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) (hrs : Nat.Coprime r s)
    (hcr : Nat.Coprime c r) :
    HasSum (fun m : ℕ => mTerm a g c n r s (m + 1))
      (innerD a D g c n r s - zeroC a g c n r s) :=
  innerD_hasSum a D g c n r s hc hs (Nat.Coprime.mul_right hrs hcr.symm)
    ((slice_contDiff hg c n r s).of_le (WithTop.coe_le_coe.mpr le_top))
    (slice_hasCompactSupport hg c n r s)
    (fun t ht => by
      have := slice_support hg c n r s t ht
      exact ⟨by linarith [this.1], this.2⟩)
    (dual_summable hg hD hε0 c n r s hc hn hr hs)

lemma tail_summable {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (hD : 1 ≤ D) (hε0 : ε0 ≤ 1) (a : ℤ) (c n r s : ℕ)
    (hc : 0 < c) (hn : 0 < n) (hr : 0 < r) (hs : 0 < s) (hrs : Nat.Coprime r s)
    (hcr : Nat.Coprime c r) (H : ℕ) :
    Summable (fun m : ℕ => mTerm a g c n r s (m + 1 + H)) := by
  have := (summable_nat_add_iff H).mpr
    (hasSum_at hg hD hε0 a c n r s hc hn hr hs hrs hcr).summable
  refine this.congr fun m => ?_
  congr 1; omega

def zeroPart (a : ℤ) (C N R S : ℝ) (b : ℕ → ℕ → ℕ → ℂ) (g : (Fin 5 → ℝ) → ℂ) : ℂ :=
  ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, b n r s *
      ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => Nat.Coprime c r), zeroC a g c n r s

def tailPart (a : ℤ) (C N R S : ℝ) (b : ℕ → ℕ → ℕ → ℂ) (g : (Fin 5 → ℝ) → ℂ) (H : ℕ) : ℂ :=
  ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
    ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, b n r s *
      ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => Nat.Coprime c r), tailC a g c n r s H

lemma mem_dyadic_pos {X : ℝ} {r : ℕ} (h : r ∈ dyadic X) : 0 < r := by
  simp only [dyadic, Finset.mem_Ioc] at h; omega

lemma quintSum_split {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (hD : 1 ≤ D) (hε0 : ε0 ≤ 1) (a : ℤ) (N R S : ℝ)
    (b : ℕ → ℕ → ℕ → ℂ) (H : ℕ) :
    quintSum a 1 0 0 C D N R S b g =
      zeroPart a C N R S b g + mainPart a C N R S b g H + tailPart a C N R S b g H := by
  rw [quintSum_eq]
  unfold zeroPart mainPart tailPart
  simp only [← sum_add_distrib, ← mul_add]
  refine sum_congr rfl fun r hr => sum_congr rfl fun s hs => sum_congr rfl fun n hn => ?_
  congr 1
  refine sum_congr rfl fun c hc => ?_
  rw [Finset.mem_filter] at hs hc
  rw [Finset.mem_Icc] at hn hc
  exact innerD_split a D g c n r s (hasSum_at hg hD hε0 a c n r s (by omega) (by omega)
    (mem_dyadic_pos hr) (mem_dyadic_pos hs.1) hs.2 hc.2) H

lemma B_nonneg {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (ν : Fin 5 → ℕ) : 0 ≤ B ν := by
  have := hg.2.2.2 ν (fun _ => 1) (fun _ => one_pos)
  simp at this; exact (norm_nonneg _).trans this

lemma bTilde_nonneg' (b : ℕ → ℕ → ℕ → ℂ) (N R S : ℝ) (n'' : ℕ) :
    0 ≤ bTildeNormSq b N R S n'' := by
  unfold bTildeNormSq; positivity

lemma J_ge (a : ℤ) (C D N R S : ℝ) (hC : 1 ≤ C) (hD : 1 ≤ D) (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hS : 1 / 2 ≤ S) (b : ℕ → ℕ → ℕ → ℂ) :
    D * Real.sqrt (N * R) * Real.sqrt (bTildeNormSq b N R S 1) ≤
      Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b) := by
  have hS0 : 0 < S := by linarith
  have hb := bTilde_nonneg' b N R S 1
  have h1 : 0 ≤ (1 : ℕ) * ∑ n'' ∈ smoothDivisors a (2 * N),
      (|(a : ℝ)| * n'') ^ (7 / 32 : ℝ) *
        (C * S * (N / n'' + R * S) * (C + D * R) + |(a : ℝ)| * N * R * S) *
        bTildeNormSq b N R S n'' := by
    refine mul_nonneg (by positivity) (sum_nonneg fun n _ => ?_)
    have := bTilde_nonneg' b N R S n
    positivity
  have h2 : 0 ≤ C * S * (C * D * Real.sqrt R) ^ (2 * (7 / 32 : ℝ)) *
      (N + R * S) ^ (1 - (7 / 32 : ℝ)) * (C + D * R) ^ (1 - 2 * (7 / 32 : ℝ)) := by positivity
  have e : D * Real.sqrt (N * R) * Real.sqrt (bTildeNormSq b N R S 1) =
      Real.sqrt (D ^ 2 * (N * R) * bTildeNormSq b N R S 1) := by
    rw [show D ^ 2 * (N * R) * bTildeNormSq b N R S 1 =
      D ^ 2 * ((N * R) * bTildeNormSq b N R S 1) by ring, Real.sqrt_mul (sq_nonneg D),
      Real.sqrt_sq (by positivity : (0:ℝ) ≤ D), Real.sqrt_mul (by positivity : (0:ℝ) ≤ N * R)]
    ring
  rw [e]
  apply Real.sqrt_le_sqrt
  unfold lichtmanJsq
  push_cast at h1 ⊢
  nlinarith [mul_nonneg h2 hb]

lemma nat_le_two_pow_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℕ, (L : ℝ) ≤ K * ((2 : ℝ) ^ L) ^ δ := by
  refine ⟨1 / (δ * Real.log 2), by positivity, fun L => ?_⟩
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e : ((2 : ℝ) ^ L) ^ δ = Real.exp (δ * L * Real.log 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos two_pos]
    ring_nf
  rw [e]
  have := Real.add_one_le_exp (δ * L * Real.log 2)
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  nlinarith [Nat.cast_nonneg (α := ℝ) L]

end Compl
end Goldbach1745928.V7.Spectral
