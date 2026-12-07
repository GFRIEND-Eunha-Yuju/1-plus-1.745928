import Goldbach1745928.V7.Transfer.LowerFLCert
import Goldbach1745928.V7.Transfer.UpperPoint

/-!
# Upper certificate (A): generic certificate from box pieces

A box piece `⟨B.cells N, c, sm, ε⟩` with `|c| ≤ 1` and a small weight `sm` supported on
divisors of `flP N ξ` below `D`, `|sm| ≤ 1` (`GoodSmall`).
* `boxPiece_coeff_supp`, `boxPiece_legal`, `boxPiece_coeff_abs_le` (as for `flPiece`);
* `cert_of_pieces`: a list of pieces, each factorable or (rank-one) below `1/2 - δ`,
  gives a `Certificate`.
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

/-- Small weights of the FL type. -/
def GoodSmall (N : ℕ) (ξ : ℝ) (D : ℕ) (sm : ℕ → ℝ) : Prop :=
  (∀ e, sm e ≠ 0 → e ∣ flP N ξ ∧ e < D) ∧ ∀ e, |sm e| ≤ 1

theorem goodSmall_flSmall (N : ℕ) (ξ : ℝ) (D : ℕ) : GoodSmall N ξ D (flSmall N ξ D) :=
  ⟨fun _ he => flSmall_supp he,
    fun _ => MathlibNt.SieveTheory.LinearSieve.abs_lowerRosserWeight_le_one _ _ _⟩

theorem goodSmall_flSmallU (N : ℕ) (ξ : ℝ) (D : ℕ) : GoodSmall N ξ D (flSmallU N ξ D) :=
  ⟨fun _ he => flSmallU_supp he,
    fun _ => MathlibNt.SieveTheory.LinearSieve.abs_upperRosserWeight_le_one _ _ _⟩

theorem boxPiece_coeff_supp {r : ℕ} {N : ℕ} (hN : 1 < N) {ξ ε c : ℝ} {D : ℕ} {sm : ℕ → ℝ}
    (hsm : GoodSmall N ξ D sm) (hDε : ∀ e : ℕ, e < D → (e : ℝ) ≤ (N : ℝ) ^ ε) (B : EBox r)
    {d : ℕ} (hd : (⟨B.cells N, c, sm, ε⟩ : Piece).coeff N d ≠ 0) :
    1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (∑ i, B.b i + ε) ∧ d.Coprime N := by
  have hd0 : d ≠ 0 := by
    rintro rfl; apply hd; simp [Piece.coeff]
  unfold Piece.coeff at hd
  have hs := right_ne_zero_of_mul hd
  obtain ⟨qe, hqe, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hc := left_ne_zero_of_mul hne
  have he := right_ne_zero_of_mul hne
  obtain ⟨heP, heD⟩ := hsm.1 _ he
  have hqe' := Nat.mem_divisorsAntidiagonal.mp hqe
  unfold cellCount at hc
  have hne' : ((cellTuples N (B.cells N)).filter fun ℓ => ∏ v, ℓ v = qe.1).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    exact hc (by rw [h]; simp)
  obtain ⟨ℓ, hℓf⟩ := hne'
  obtain ⟨hℓ, hq⟩ := Finset.mem_filter.mp hℓf
  have hde : d = qe.1 * qe.2 := hqe'.1.symm
  refine ⟨Nat.one_le_iff_ne_zero.mpr hd0, ?_, ?_⟩
  · have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [Real.rpow_add hN0, hde, Nat.cast_mul, ← hq]
    exact mul_le_mul (prod_cell_le hN B hℓ) (hDε _ heD) (Nat.cast_nonneg _) (by positivity)
  · rw [hde, ← hq]
    refine Nat.Coprime.mul_left (Nat.Coprime.prod_left fun v _ => ?_)
      (goldbachS1_dvd_prodPrimes_coprime_N heP)
    obtain ⟨_, _, hp⟩ := cellTuples_mem hℓ v
    have hall : ℓ v ∈ allowedPrimes N := by
      simp only [cellTuples, Fintype.mem_piFinset, Finset.mem_filter] at hℓ
      exact (hℓ v).2
    exact (Nat.Prime.coprime_iff_not_dvd hp).mpr (Finset.mem_filter.mp hall).2.2.2

theorem boxPiece_legal {r : ℕ} {N : ℕ} (hN : 1 < N) {ξ ε c δ ε₀ : ℝ} {D Q : ℕ}
    {sm : ℕ → ℝ} (hsm : GoodSmall N ξ D sm) (hε : 0 < ε) (hεε : ε ≤ ε₀)
    (hDε : ∀ e : ℕ, e < D → (e : ℝ) ≤ (N : ℝ) ^ ε) (B : EBox r) (hεa : ∀ i, ξ ≤ B.a i)
    (hQ : ∀ d : ℕ, (d : ℝ) ≤ (N : ℝ) ^ (∑ i, B.b i + ε) → d ≤ Q)
    (hf : Factorable δ ((⟨B.cells N, c, sm, ε⟩ : Piece).exps N)) :
    (⟨B.cells N, c, sm, ε⟩ : Piece).Legal δ ε₀ N Q := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  refine ⟨hε, hεε, fun e he => ?_, fun e => hsm.2 e, hf, fun d hd => ?_, fun c hc => ?_⟩
  · obtain ⟨heP, heD⟩ := hsm.1 e he
    have hP0 := goldbachS1ProdPrimes_ne_zero N ((N : ℝ) ^ ξ)
    exact ⟨Nat.one_le_iff_ne_zero.mpr fun h0 => hP0 (Nat.eq_zero_of_zero_dvd (h0 ▸ heP)),
      hDε e heD, goldbachS1_dvd_prodPrimes_coprime_N heP⟩
  · exact hQ d (boxPiece_coeff_supp hN hsm hDε B hd).2.1
  · intro p e hp hlo he hdvd
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    obtain ⟨heP, heD⟩ := hsm.1 e he
    have hP0 := goldbachS1ProdPrimes_ne_zero N ((N : ℝ) ^ ξ)
    have he0 : e ≠ 0 := fun h0 => hP0 (Nat.eq_zero_of_zero_dvd (h0 ▸ heP))
    have h1 : ⌊(N : ℝ) ^ B.a i⌋₊ + 1 ≤ p := hlo
    have e2 : (N : ℝ) ^ (B.a i) < (p : ℝ) := (Nat.floor_lt (by positivity)).mp (by omega)
    have e1 : (N : ℝ) ^ ξ ≤ (N : ℝ) ^ (B.a i) := Real.rpow_le_rpow_of_exponent_le hN1.le (hεa i)
    have e3 := ((prime_dvd_flP hp).mp (hdvd.trans heP)).1
    linarith

theorem boxPiece_coeff_abs_le {r : ℕ} {N : ℕ} (hN : 1 < N) {ξ ε c : ℝ} {D : ℕ} {sm : ℕ → ℝ}
    (hsm : GoodSmall N ξ D sm) (hc : |c| ≤ 1) (hε : 0 < ε)
    (hDε : ∀ e : ℕ, e < D → (e : ℝ) ≤ (N : ℝ) ^ ε) (B : EBox r) (hεa : ∀ i, ξ ≤ B.a i) (d : ℕ) :
    |(⟨B.cells N, c, sm, ε⟩ : Piece).coeff N d| ≤ (r.factorial : ℝ) := by
  have hL := boxPiece_legal (c := c) (δ := 1) (ε₀ := ε)
    (Q := ⌈(N : ℝ) ^ (∑ i, B.b i + ε)⌉₊) hN hsm hε le_rfl hDε B hεa
    (fun d hd => by exact_mod_cast hd.trans (Nat.le_ceil _)) (factorable_one _)
  have := Piece.coeff_abs_le hL d
  have hlen : (B.cells N).length = r := List.length_ofFn
  simp only [hlen] at this
  calc _ ≤ |c| * (r.factorial : ℝ) := this
    _ ≤ 1 * (r.factorial : ℝ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := one_mul _

/-- A box piece of any rank. -/
structure BPiece where
  rk : ℕ
  B : EBox rk
  c : ℝ
  sm : ℕ → ℝ

/-- The `Piece` of a box piece at small level `ε`. -/
noncomputable def BPiece.toPiece (N : ℕ) (ε : ℝ) (p : BPiece) : Piece :=
  ⟨p.B.cells N, p.c, p.sm, ε⟩

theorem sum_filter_add_not {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    (f : α → ℝ) :
    ((l.filter fun a => P a).map f).sum + ((l.filter fun a => ¬ P a).map f).sum =
      (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : P a
    · simp only [decide_not] at ih; simp [h]; linarith
    · simp only [decide_not] at ih; simp [h]; linarith

/-- **Generic certificate from box pieces.** -/
theorem cert_of_pieces {k N : ℕ} (hN : 1 < N) {ξ ε δ ε₀ : ℝ} {D : ℕ} (hε : 0 < ε)
    (hεε : ε ≤ ε₀) (hDε : ∀ e : ℕ, e < D → (e : ℝ) ≤ (N : ℝ) ^ ε) (ps : List BPiece) (R : ℕ)
    (hsm : ∀ p ∈ ps, GoodSmall N ξ D p.sm) (hc : ∀ p ∈ ps, |p.c| ≤ 1)
    (hrk : ∀ p ∈ ps, p.rk ≤ R) (hεa : ∀ p ∈ ps, ∀ i, ξ ≤ p.B.a i)
    (hlev : ∀ p ∈ ps, ∑ i, p.B.b i + ε ≤ 3 / 5)
    (hcase : ∀ p ∈ ps, Factorable δ ((p.toPiece N ε).exps N) ∨
      (k = 1 ∧ ∑ i, p.B.b i + ε ≤ 1 / 2 - δ)) :
    Certificate δ ε₀ ((ps.length : ℝ) * R.factorial + R + ps.length + 1) k N
      ⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊ (fun d => (ps.map fun p => (p.toPiece N ε).coeff N d).sum) := by
  set Q := ⌊(N : ℝ) ^ (3 / 5 : ℝ)⌋₊
  set M : ℝ := (ps.length : ℝ) * R.factorial + R + ps.length + 1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hR0 : (0 : ℝ) ≤ R.factorial := by positivity
  have hRf : ∀ p ∈ ps, (p.rk.factorial : ℝ) ≤ R.factorial := fun p hp => by
    exact_mod_cast Nat.factorial_le (hrk p hp)
  have hQ : ∀ p ∈ ps, ∀ d : ℕ, (d : ℝ) ≤ (N : ℝ) ^ (∑ i, p.B.b i + ε) → d ≤ Q := by
    intro p hp d hd
    exact Nat.le_floor (hd.trans (Real.rpow_le_rpow_of_exponent_le hN1 (hlev p hp)))
  have hsupp : ∀ p ∈ ps, ∀ d, (p.toPiece N ε).coeff N d ≠ 0 →
      1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ (∑ i, p.B.b i + ε) ∧ d.Coprime N :=
    fun p hp d hd => boxPiece_coeff_supp hN (hsm p hp) hDε p.B hd
  have habs : ∀ p ∈ ps, ∀ d, |(p.toPiece N ε).coeff N d| ≤ R.factorial := fun p hp d =>
    (boxPiece_coeff_abs_le hN (hsm p hp) (hc p hp) hε hDε p.B (hεa p hp) d).trans (hRf p hp)
  set F : BPiece → Prop := fun p => Factorable δ ((p.toPiece N ε).exps N)
  set bad := ps.filter fun p => ¬ F p
  set good := ps.filter fun p => F p
  have hbadsub : ∀ p ∈ bad, p ∈ ps := fun p hp => (List.mem_filter.mp hp).1
  have hgoodsub : ∀ p ∈ good, p ∈ ps := fun p hp => (List.mem_filter.mp hp).1
  have hlen : (bad.length : ℝ) ≤ ps.length := by exact_mod_cast List.length_filter_le _ _
  have hlen' : (good.length : ℝ) ≤ ps.length := by exact_mod_cast List.length_filter_le _ _
  refine ⟨Nat.floor_le (by positivity), ⟨fun d => (bad.map fun p => (p.toPiece N ε).coeff N d).sum,
      good.map fun p => p.toPiece N ε, fun d => ?_, fun d => ?_, fun d hd => ?_, ?_,
      fun P hP => ?_⟩, fun d hd => ?_⟩
  · rw [List.map_map, add_comm]
    exact (sum_filter_add_not ps F _).symm
  · calc |(bad.map fun p => (p.toPiece N ε).coeff N d).sum|
        ≤ (bad.map fun p => |(p.toPiece N ε).coeff N d|).sum := by
          induction bad with
          | nil => simp
          | cons a l ih => simp only [List.map_cons, List.sum_cons]; exact
              (abs_add_le _ _).trans (add_le_add le_rfl ih)
      _ ≤ (bad.map fun _ => (R.factorial : ℝ)).sum :=
          List.sum_le_sum fun p hp => habs p (hbadsub p hp) d
      _ = bad.length * R.factorial := by simp
      _ ≤ M := by simp only [M]; nlinarith [(R.cast_nonneg : (0:ℝ) ≤ R),
          (ps.length.cast_nonneg : (0:ℝ) ≤ ps.length)]
  · obtain ⟨x, hx, hne⟩ := List.exists_mem_ne_zero_of_sum_ne_zero hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have hps := hbadsub p hp
    have hnf : ¬ F p := by simpa using (List.mem_filter.mp hp).2
    have hk := (hcase p hps).resolve_left hnf
    obtain ⟨h1, h2, h3⟩ := hsupp p hps d hne
    exact ⟨hk.1, h1, hQ p hps d h2, h2.trans (Real.rpow_le_rpow_of_exponent_le hN1 hk.2), h3⟩
  · rw [List.length_map]
    simp only [M]; nlinarith [(R.cast_nonneg : (0:ℝ) ≤ R)]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hP
    have hps := hgoodsub p hp
    have hf : F p := by simpa using (List.mem_filter.mp hp).2
    refine ⟨?_, ?_, boxPiece_legal hN (hsm p hps) hε hεε hDε p.B (hεa p hps) (hQ p hps) hf⟩
    · show (p.B.cells N).length ≤ M
      rw [EBox.cells, List.length_ofFn]
      have : (p.rk : ℝ) ≤ R := by exact_mod_cast hrk p hps
      simp only [M]; nlinarith [(ps.length.cast_nonneg : (0:ℝ) ≤ ps.length)]
    · show |p.c| ≤ M
      refine (hc p hps).trans ?_
      simp only [M]; nlinarith [(ps.length.cast_nonneg : (0:ℝ) ≤ ps.length),
        (R.cast_nonneg : (0:ℝ) ≤ R)]
  · obtain ⟨x, hx, hne⟩ := List.exists_mem_ne_zero_of_sum_ne_zero hd
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨h1, h2, -⟩ := hsupp p hp d hne
    exact ⟨h1, hQ p hp d h2⟩

end Goldbach1745928.V7.Transfer
