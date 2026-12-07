import Goldbach1745928.V7.Transfer.LargeCoreStmt
import Goldbach1745928.V7.Transfer.LargeTau

/-!
# V7 §3.7–§3.9: the rough-`Λ` core from the core lemmas

`lamCore1_proved`, `lamCore2_proved`: Heath-Brown expansion (`wErr_lam_expand`) of each
rough `Λ`-slot; each term has a medium factor (`medium_term`) or none (`noMedium1`,
`noMedium2`); the `O((log N)^{12})` terms are absorbed by a higher accuracy.
-/

open Finset
open scoped Classical ArithmeticFunction.Moebius

namespace Goldbach1745928.V7.Transfer

open ArithmeticFunction MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem hbKinds_length_le (j : ℕ) : (hbKinds j).length ≤ 6 := by
  unfold hbKinds; split <;> simp

theorem abs_hbCoef_le (j : ℕ) : |hbCoef j| ≤ 3 := by
  unfold hbCoef; split <;> norm_num

theorem hbList_length (j : ℕ) (r : Fin (hbKinds j).length → ℕ) :
    (hbList j r).length ≤ 6 := by
  rw [hbList, List.length_ofFn]; exact hbKinds_length_le j

/-- The Heath-Brown sum of uniformly bounded terms. -/
theorem hb_sum_le (K : ℕ) (F : ∀ j : ℕ, (Fin (hbKinds j).length → ℕ) → ℝ) {E : ℝ}
    (hE : 0 ≤ E) (h : ∀ j r, |F j r| ≤ E) :
    |∑ j ∈ Icc 1 3, hbCoef j *
        ∑ r ∈ Fintype.piFinset (fun _ : Fin (hbKinds j).length => range (K + 1)), F j r| ≤
      9 * ((K + 1 : ℕ) : ℝ) ^ 6 * E := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hj : ∀ j ∈ Icc 1 3, |hbCoef j *
        ∑ r ∈ Fintype.piFinset (fun _ : Fin (hbKinds j).length => range (K + 1)), F j r| ≤
      3 * (((K + 1 : ℕ) : ℝ) ^ 6 * E) := by
    intro j _
    rw [abs_mul]
    refine mul_le_mul (abs_hbCoef_le j) ?_ (abs_nonneg _) (by norm_num)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun r _ => h j r).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset, Finset.prod_const,
      Finset.card_range, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul_of_nonneg_right ?_ hE
    push_cast
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)])
      (hbKinds_length_le j)
  refine (Finset.sum_le_sum hj).trans (le_of_eq ?_)
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
  norm_num
  ring

theorem coeff_abs_le_const {δ ε₀ M : ℝ} {N Q : ℕ} {P : Piece} (hP : P.Legal δ ε₀ N Q)
    (hl : (P.cells.length : ℝ) ≤ M) (hc : |P.coef| ≤ M) (d : ℕ) :
    |P.coeff N d| ≤ |M| * ((⌊M⌋₊).factorial : ℝ) := by
  refine (Piece.coeff_abs_le hP d).trans ?_
  have : P.cells.length ≤ ⌊M⌋₊ := Nat.le_floor hl
  exact mul_le_mul (hc.trans (le_abs_self M)) (by exact_mod_cast Nat.factorial_le this)
    (by positivity) (abs_nonneg _)

theorem coeff_coprime {δ ε₀ : ℝ} {N Q : ℕ} {P : Piece} (hP : P.Legal δ ε₀ N Q) {d : ℕ}
    (hd : P.coeff N d ≠ 0) : d.Coprime N := by
  unfold Piece.coeff at hd
  obtain ⟨x, hx, hfx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hd)
  obtain ⟨hx1, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have hc : cellCount N P.cells x.1 ≠ 0 := left_ne_zero_of_mul hfx
  have hs := (hP.small_supp _ (right_ne_zero_of_mul hfx)).2.2
  rw [← hx1]
  refine Nat.Coprime.mul_left ?_ hs
  unfold cellCount at hc
  obtain ⟨ℓ, hℓ⟩ := Finset.card_ne_zero.mp (by exact_mod_cast hc)
  obtain ⟨hm, hq⟩ := Finset.mem_filter.mp hℓ
  rw [← hq]
  refine Nat.Coprime.prod_left fun v _ => ?_
  have hm' := Fintype.mem_piFinset.mp hm v
  simp only [Finset.mem_filter, allowedPrimes, Finset.mem_range] at hm'
  obtain ⟨_, _, hp, _, hnd⟩ := hm'
  exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hnd

theorem facAF_LTN' {N : ℕ} (hN : 1 ≤ Real.log N) (z : ℝ) (Y : ℕ) (f : SlotKind × ℕ) :
    LTN N (Real.log N) 1 (facAF z Y f) := by
  intro n hn
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · simp
  rw [fouvryTau_order_one hn0.ne', Nat.cast_one, mul_one, facAF_apply]
  split_ifs
  · rcases f with ⟨s, r⟩
    cases s with
    | one => simp only [SlotKind.raw, abs_one]; exact hN
    | mob =>
      have h : |((μ n : ℤ) : ℝ)| ≤ 1 := by
        rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      exact h.trans hN
    | log =>
      simp only [SlotKind.raw]
      rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
      exact Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hn.le)
  · rw [abs_zero]; linarith

theorem prodFac_LTN' {N : ℕ} (hN : 1 ≤ Real.log N) (z : ℝ) (Y : ℕ) (l : List (SlotKind × ℕ)) :
    LTN N (Real.log N ^ l.length) l.length (prodFac z Y l) := by
  induction l with
  | nil =>
    intro n _
    show |(1 : ArithmeticFunction ℝ) n| ≤ 1 * ((((zeta : ArithmeticFunction ℕ) ^ 0) n : ℕ) : ℝ)
    rw [pow_zero, ArithmeticFunction.one_apply, ArithmeticFunction.one_apply]
    split_ifs <;> simp
  | cons f l ih =>
    have h := (facAF_LTN' hN z Y f).mul ih (by linarith)
    have e : prodFac z Y (f :: l) = facAF z Y f * prodFac z Y l := by
      simp [prodFac, List.map_cons, List.prod_cons]
    rw [e, List.length_cons, pow_succ', add_comm l.length 1]
    exact h

theorem tau6_ge_one {m : ℕ} (hm : m ≠ 0) : (1 : ℝ) ≤ (fouvryTau 6 m : ℝ) := by
  have h := fouvryTau_mono_order (show 1 ≤ 6 by norm_num) hm
  rw [fouvryTau_order_one hm] at h
  exact_mod_cast h

theorem le_log6_tau {N m : ℕ} (hN : 1 ≤ Real.log N) (hm : m ≠ 0) {x : ℝ}
    (hx : x ≤ Real.log N) : x ≤ Real.log N ^ 6 * (fouvryTau 6 m : ℝ) := by
  have h1 : Real.log N ≤ Real.log N ^ 6 := le_self_pow₀ hN (by norm_num)
  have h2 : Real.log N ^ 6 ≤ Real.log N ^ 6 * (fouvryTau 6 m : ℝ) :=
    le_mul_of_one_le_right (by positivity) (tau6_ge_one hm)
  linarith

theorem one_bound {N : ℕ} (hN : 1 ≤ Real.log N) (m : ℕ) :
    |(1 : ArithmeticFunction ℝ) m| ≤ Real.log N ^ 6 * (fouvryTau 6 m : ℝ) := by
  rw [ArithmeticFunction.one_apply]
  split_ifs with h
  · subst h; rw [abs_one]; exact le_log6_tau hN one_ne_zero hN
  · rw [abs_zero]; have := pow_nonneg (show (0 : ℝ) ≤ Real.log N by linarith) 6; positivity

theorem one_supp (m : ℕ) (hm : (1 : ArithmeticFunction ℝ) m ≠ 0) : 1 ≤ m ∧ m < 2 := by
  rw [ArithmeticFunction.one_apply] at hm
  split_ifs at hm with h
  · omega
  · exact absurd rfl hm

theorem lam_bound {N : ℕ} (hN : 1 ≤ Real.log N) (z : ℝ) {lo t : ℕ} (hlo : 1 ≤ lo)
    (ht : t ≤ N) (m : ℕ) :
    |lamAF z lo t m| ≤ Real.log N ^ 6 * (fouvryTau 6 m : ℝ) := by
  have hL0 : (0 : ℝ) ≤ Real.log N ^ 6 * (fouvryTau 6 m : ℝ) := by
    have := pow_nonneg (show (0 : ℝ) ≤ Real.log N by linarith) 6; positivity
  rw [lamAF_apply]
  split_ifs with h1 h2
  · have hm0 : m ≠ 0 := by omega
    refine le_log6_tau hN hm0 ?_
    rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm0) (by exact_mod_cast (by omega : m ≤ N)))
  · rw [abs_zero]; exact hL0
  · rw [abs_zero]; exact hL0

theorem lam_supp (z : ℝ) (lo t m : ℕ) (hm : lamAF z lo t m ≠ 0) : lo ≤ m ∧ m < t := by
  by_contra h
  exact hm (by rw [lamAF_apply, if_neg h])

theorem cutProd_bound {N : ℕ} (hN : 1 ≤ Real.log N) (z : ℝ) (Y : ℕ) {l : List (SlotKind × ℕ)}
    (hl : l.length ≤ 6) {lo t : ℕ} (ht : t ≤ N) (m : ℕ) :
    |cutAF lo t (prodFac z Y l) m| ≤ Real.log N ^ 6 * (fouvryTau 6 m : ℝ) := by
  rw [cutAF_apply]
  split_ifs with h
  · exact (prodFac_LTN' hN z Y l).mono (pow_nonneg (by linarith) _)
      (pow_le_pow_right₀ hN hl) hl m (by omega)
  · rw [abs_zero]; have := pow_nonneg (show (0 : ℝ) ≤ Real.log N by linarith) 6; positivity

theorem cut_supp (lo t : ℕ) (f : ArithmeticFunction ℝ) (m : ℕ) (hm : cutAF lo t f m ≠ 0) :
    lo ≤ m ∧ m < t := by
  rw [cutAF_apply] at hm
  split_ifs at hm with h
  · exact h
  · exact absurd rfl hm

theorem prodFac_erase {z : ℝ} {Y : ℕ} {l : List (SlotKind × ℕ)} {f : SlotKind × ℕ}
    (hf : f ∈ l) : prodFac z Y l = facAF z Y f * prodFac z Y (l.erase f) := by
  unfold prodFac
  rw [((List.perm_cons_erase hf).map (facAF z Y)).prod_eq, List.map_cons, List.prod_cons]

theorem absorb12 {L N K₀ A : ℝ} (hL : 1 ≤ L) (hN : 0 ≤ N) (hK : K₀ ≤ L) :
    K₀ * L ^ 12 * (N / L ^ (|A| + 13)) ≤ N / L ^ A := by
  have hL0 : 0 < L := by linarith
  have hsplit : L ^ (|A| + 13) = L ^ |A| * L * L ^ 12 := by
    rw [show |A| + 13 = |A| + 1 + 12 by ring, Real.rpow_add hL0, Real.rpow_add hL0,
      Real.rpow_one]
    norm_cast
  have hLA : 0 < L ^ |A| := Real.rpow_pos_of_pos hL0 _
  have heq : K₀ * L ^ 12 * (N / L ^ (|A| + 13)) = (K₀ / L) * (N / L ^ |A|) := by
    rw [hsplit]; field_simp
  rw [heq]
  have h1 : K₀ / L ≤ 1 := (div_le_one hL0).mpr hK
  have h2 : N / L ^ |A| ≤ N / L ^ A :=
    div_le_div_of_nonneg_left hN (Real.rpow_pos_of_pos hL0 _)
      (Real.rpow_le_rpow_of_exponent_le hL (le_abs_self A))
  have h3 : 0 ≤ N / L ^ |A| := by positivity
  calc K₀ / L * (N / L ^ |A|) ≤ 1 * (N / L ^ |A|) :=
        mul_le_mul_of_nonneg_right h1 h3
    _ ≤ N / L ^ A := by rw [one_mul]; exact h2

/-- Eventually `2 ≤ N` and `81·3^12 ≤ log N`. -/
theorem large_eventually : ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N ∧ (81 * 3 ^ 12 : ℝ) ≤ Real.log N := by
  refine ⟨⌈Real.exp (81 * 3 ^ 12)⌉₊ + 2, fun N hN => ⟨by omega, ?_⟩⟩
  have hNe : Real.exp (81 * 3 ^ 12) ≤ N :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈Real.exp (81 * 3 ^ 12)⌉₊ ≤ N))
  have := Real.log_le_log (Real.exp_pos _) hNe
  rwa [Real.log_exp] at this

/-- `K = log₂ N + 1`: `N ≤ 2^K` and `1 ≤ K + 1 ≤ 3 log N`. -/
theorem natLog_facts {N : ℕ} (hL : 2 ≤ Real.log N) :
    N ≤ 2 ^ (Nat.log 2 N + 1) ∧ (1 : ℝ) ≤ ((Nat.log 2 N + 1 + 1 : ℕ) : ℝ) ∧
      ((Nat.log 2 N + 1 + 1 : ℕ) : ℝ) ≤ 3 * Real.log N := by
  refine ⟨(Nat.lt_pow_succ_log_self (by norm_num) N).le, by push_cast; linarith [
    (Nat.cast_nonneg (Nat.log 2 N) : (0 : ℝ) ≤ _)], ?_⟩
  have hN0 : N ≠ 0 := by
    rintro rfl; simp at hL; linarith
  have hpow : ((2 : ℝ) ^ Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 hN0
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have h2 := Real.log_two_gt_d9
  have hk0 : (0 : ℝ) ≤ Nat.log 2 N := by positivity
  push_cast
  nlinarith

theorem const_le {x L : ℝ} (h1 : 1 ≤ x) (h : x ≤ 3 * L) :
    81 * x ^ 12 ≤ 81 * 3 ^ 12 * L ^ 12 := by
  have := pow_le_pow_left₀ (by linarith) h 12
  rw [mul_pow] at this; nlinarith

theorem one_lt_lo {N lo : ℕ} {δ : ℝ} (hN : 2 ≤ N) (hδ : 0 < δ)
    (hlo : (N : ℝ) ^ (1 / 3 + δ / 8) < lo) : 2 ≤ lo := by
  have : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 3 + δ / 8) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by positivity)
  have : (1 : ℝ) < lo := by linarith
  exact_mod_cast this

/-- **The rough-`Λ` core, rank one.** -/
theorem lamCore1_proved (h52 : Lichtman.LichtmanProp52) {B δ ε₀ M A : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) (hε₀ : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (P : Piece),
      (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) → (P.cells.length : ℝ) ≤ M → |P.coef| ≤ M →
      P.Legal δ ε₀ N Q → ∀ lo t : ℕ,
        (N : ℝ) ^ (1 / 3 + δ / 8) < lo → lo ≤ t → t ≤ 2 * lo + 1 →
        (N : ℝ) / Real.log N ^ B ≤ lo → t - 1 < N →
        |wErr N Q (P.coeff N) (lamAF (Lichtman.z0 N) lo t)| ≤ (N : ℝ) / Real.log N ^ A := by
  obtain ⟨N₁, hN₁⟩ := medium_term h52 (M := M) (A := |A| + 13) hB hδ hδ1 hε₀
  obtain ⟨N₂, hN₂⟩ := noMedium1 (Cc := |M| * ((⌊M⌋₊).factorial : ℝ)) (A := |A| + 13) hB hδ hδ1
  obtain ⟨N₃, hN₃⟩ := large_eventually
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro N hN hev Q P hQ hl hc hP lo t hlo hlot ht hloB htN
  obtain ⟨hN2, hLC⟩ := hN₃ N (le_of_max_le_right hN)
  have hNa : N₁ ≤ N := le_trans (le_max_left _ _) (le_of_max_le_left hN)
  have hNb : N₂ ≤ N := le_trans (le_max_right _ _) (le_of_max_le_left hN)
  set L := Real.log N with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hL2 : 2 ≤ L := by linarith
  obtain ⟨hK, hK1, hK3⟩ := natLog_facts hL2
  set z := Lichtman.z0 N
  set E : ℝ := (N : ℝ) / L ^ (|A| + 13)
  have hE0 : 0 ≤ E := by
    have : 0 < L ^ (|A| + 13) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hlo2 := one_lt_lo hN2 hδ hlo
  have hterm : ∀ j r, |wErr N Q (P.coeff N)
      (cutAF lo t (prodFac z (hbY lo) (hbList j r)) * 1)| ≤ E := by
    intro j r
    have hlen := hbList_length j r
    by_cases hm : ∃ f ∈ hbList j r, IsMed N δ f
    · obtain ⟨f, hf, hmed⟩ := hm
      rw [prodFac_erase hf]
      exact hN₁ N hNa hev Q P hQ hl hc hP f ((hbList j r).erase f) (hbY lo) lo t 1 2 1 hmed
        (by rw [List.length_erase_of_mem hf]; omega) (one_bound hL1) one_supp hlo hlot ht
        le_rfl (by simpa using hloB) (by simpa using htN)
    · push Not at hm
      rw [mul_one]
      exact hN₂ N hNb Q (P.coeff N) hQ (coeff_abs_le_const hP hl hc)
        (fun d hd => coeff_coprime hP hd) _ lo t hlen hm hlo hlot ht hloB htN
  rw [show lamAF z lo t = lamAF z lo t * 1 from (mul_one _).symm,
    wErr_lam_expand (P.coeff N) z (by omega) ht hK 1]
  refine (hb_sum_le _ (fun j r => wErr N Q (P.coeff N)
      (cutAF lo t (prodFac z (hbY lo) (hbList j r)) * 1)) hE0 hterm).trans ?_
  set x : ℝ := ((Nat.log 2 N + 1 + 1 : ℕ) : ℝ)
  have hx6 : 9 * x ^ 6 ≤ 81 * x ^ 12 := by
    have := pow_le_pow_right₀ hK1 (show 6 ≤ 12 by norm_num); nlinarith
  calc 9 * x ^ 6 * E ≤ 81 * 3 ^ 12 * L ^ 12 * E :=
        mul_le_mul_of_nonneg_right (hx6.trans (const_le hK1 hK3)) hE0
    _ ≤ (N : ℝ) / L ^ A := absorb12 hL1 (Nat.cast_nonneg _) hLC

/-- **The rough-`Λ` core, rank two.** -/
theorem lamCore2_proved (h52 : Lichtman.LichtmanProp52) {B δ ε₀ M A : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 1000) (hε₀ : 0 < ε₀) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → ∀ (Q : ℕ) (P : Piece),
      (Q : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) → (P.cells.length : ℝ) ≤ M → |P.coef| ≤ M →
      P.Legal δ ε₀ N Q → ∀ lo₁ t₁ lo₂ t₂ : ℕ,
        (N : ℝ) ^ (1 / 3 + δ / 8) < lo₁ → lo₁ ≤ t₁ → t₁ ≤ 2 * lo₁ + 1 →
        (N : ℝ) ^ (1 / 3 + δ / 8) < lo₂ → lo₂ ≤ t₂ → t₂ ≤ 2 * lo₂ + 1 →
        (N : ℝ) / Real.log N ^ B ≤ (lo₁ : ℝ) * lo₂ → (t₁ - 1) * (t₂ - 1) < N →
        |wErr N Q (P.coeff N) (lamAF (Lichtman.z0 N) lo₁ t₁ * lamAF (Lichtman.z0 N) lo₂ t₂)| ≤
          (N : ℝ) / Real.log N ^ A := by
  obtain ⟨N₁, hN₁⟩ := medium_term h52 (M := M) (A := |A| + 13) hB hδ hδ1 hε₀
  obtain ⟨N₂, hN₂⟩ := noMedium2 (Cc := |M| * ((⌊M⌋₊).factorial : ℝ)) (A := |A| + 13) hB hδ hδ1
  obtain ⟨N₃, hN₃⟩ := large_eventually
  refine ⟨max (max N₁ N₂) N₃, ?_⟩
  intro N hN hev Q P hQ hl hc hP lo₁ t₁ lo₂ t₂ hlo₁ hlot₁ ht₁ hlo₂ hlot₂ ht₂ hloB htN
  obtain ⟨hN2, hLC⟩ := hN₃ N (le_of_max_le_right hN)
  have hNa : N₁ ≤ N := le_trans (le_max_left _ _) (le_of_max_le_left hN)
  have hNb : N₂ ≤ N := le_trans (le_max_right _ _) (le_of_max_le_left hN)
  set L := Real.log N with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hL2 : 2 ≤ L := by linarith
  obtain ⟨hK, hK1, hK3⟩ := natLog_facts hL2
  set K := Nat.log 2 N + 1
  set z := Lichtman.z0 N
  set E : ℝ := (N : ℝ) / L ^ (|A| + 13)
  have hE0 : 0 ≤ E := by
    have : 0 < L ^ (|A| + 13) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have h1 := one_lt_lo hN2 hδ hlo₁
  have h2 := one_lt_lo hN2 hδ hlo₂
  have ht₁N : t₁ ≤ N := by
    have : t₁ - 1 ≤ (t₁ - 1) * (t₂ - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have ht₂N : t₂ ≤ N := by
    have : t₂ - 1 ≤ (t₁ - 1) * (t₂ - 1) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hloB' : (N : ℝ) / Real.log N ^ B ≤ (lo₂ : ℝ) * lo₁ := by rw [mul_comm]; exact hloB
  have htN' : (t₂ - 1) * (t₁ - 1) < N := by rw [mul_comm]; exact htN
  have hc' := coeff_abs_le_const hP hl hc
  have hcop : ∀ d, P.coeff N d ≠ 0 → d.Coprime N := fun d hd => coeff_coprime hP hd
  -- the inner sum (second slot expanded)
  have hinner : ∀ (l₁ : List (SlotKind × ℕ)), l₁.length ≤ 6 → (∀ f ∈ l₁, ¬ IsMed N δ f) →
      ∀ j r, |wErr N Q (P.coeff N) (cutAF lo₂ t₂ (prodFac z (hbY lo₂) (hbList j r)) *
        cutAF lo₁ t₁ (prodFac z (hbY lo₁) l₁))| ≤ E := by
    intro l₁ hl₁ hm₁ j r
    have hlen := hbList_length j r
    by_cases hm : ∃ f ∈ hbList j r, IsMed N δ f
    · obtain ⟨f, hf, hmed⟩ := hm
      rw [prodFac_erase hf]
      exact hN₁ N hNa hev Q P hQ hl hc hP f ((hbList j r).erase f) (hbY lo₂) lo₂ t₂ lo₁ t₁ _
        hmed (by rw [List.length_erase_of_mem hf]; omega) (cutProd_bound hL1 z _ hl₁ ht₁N)
        (cut_supp _ _ _) hlo₂ hlot₂ ht₂ (by omega) hloB' htN'
    · push Not at hm
      rw [mul_comm]
      exact hN₂ N hNb Q (P.coeff N) hQ hc' hcop l₁ _ lo₁ t₁ lo₂ t₂ hl₁ hlen hm₁ hm hlo₁ hlot₁
        ht₁ hlo₂ hlot₂ ht₂ hloB htN
  have hterm : ∀ j r, |wErr N Q (P.coeff N)
      (cutAF lo₁ t₁ (prodFac z (hbY lo₁) (hbList j r)) * lamAF z lo₂ t₂)| ≤
        9 * ((K + 1 : ℕ) : ℝ) ^ 6 * E := by
    intro j r
    have hlen := hbList_length j r
    have hx1 : (1 : ℝ) ≤ 9 * ((K + 1 : ℕ) : ℝ) ^ 6 := by
      have := one_le_pow₀ (n := 6) hK1; linarith
    by_cases hm : ∃ f ∈ hbList j r, IsMed N δ f
    · obtain ⟨f, hf, hmed⟩ := hm
      rw [prodFac_erase hf]
      refine (hN₁ N hNa hev Q P hQ hl hc hP f ((hbList j r).erase f) (hbY lo₁) lo₁ t₁ lo₂ t₂
        _ hmed (by rw [List.length_erase_of_mem hf]; omega) (lam_bound hL1 z (by omega) ht₂N)
        (lam_supp z lo₂ t₂) hlo₁ hlot₁ ht₁ (by omega) hloB htN).trans ?_
      exact le_mul_of_one_le_left hE0 hx1
    · push Not at hm
      rw [mul_comm, wErr_lam_expand (P.coeff N) z (by omega) ht₂ hK]
      exact hb_sum_le _ (fun j' r' => wErr N Q (P.coeff N)
        (cutAF lo₂ t₂ (prodFac z (hbY lo₂) (hbList j' r')) *
          cutAF lo₁ t₁ (prodFac z (hbY lo₁) (hbList j r)))) hE0 (hinner _ hlen hm)
  rw [wErr_lam_expand (P.coeff N) z (by omega) ht₁ hK]
  have h9 : 0 ≤ 9 * ((K + 1 : ℕ) : ℝ) ^ 6 * E := by positivity
  refine (hb_sum_le _ (fun j r => wErr N Q (P.coeff N)
      (cutAF lo₁ t₁ (prodFac z (hbY lo₁) (hbList j r)) * lamAF z lo₂ t₂)) h9 hterm).trans ?_
  set x : ℝ := ((K + 1 : ℕ) : ℝ)
  calc 9 * x ^ 6 * (9 * x ^ 6 * E) = 81 * x ^ 12 * E := by ring
    _ ≤ 81 * 3 ^ 12 * L ^ 12 * E := mul_le_mul_of_nonneg_right (const_le hK1 hK3) hE0
    _ ≤ (N : ℝ) / L ^ A := absorb12 hL1 (Nat.cast_nonneg _) hLC

end Goldbach1745928.V7.Transfer
