import Goldbach1745928.V7.Spectral.CompAssembly

/-!
# Completion step: final assembly, Theorem 1.8 (`q₀ = 1`) from Theorem 10.2 (owner: yuju)

* `ε₀ > 1/2`: trivial bound `|quintSum| ≤ 4√6 B(0) C√S · D√(NR)‖b‖ ≤ X^{3/2} 𝒥`.
* `ε₀ ≤ 1/2` (`main_case`): Poisson split; zero frequency (`zero_part_le`), dyadic blocks
  `2^i/2 ≤ (CS/D)X^{2ε₀}` bounded by Theorem 10.2 and `numerics`, the number of blocks
  `≪ X^{ε}`, tail `m > (CS/D)X^{2ε₀}` by `k = ⌈8/ε₀⌉ + 4` integrations by parts.
All bounds are run with `X' = 2X ≥ 1` (since `S ≥ 1/2` only).
-/
noncomputable section
open Complex Finset
namespace Goldbach1745928.V7.Spectral
namespace Compl

lemma tail_numeric (X C S D ε0 : ℝ) (k : ℕ) (hX : 1 ≤ X) (hC : 1 ≤ C) (hCX : C ≤ X)
    (hS : 0 < S) (hSX : S ≤ X) (hD : 1 ≤ D) (hDX : D ≤ X) (hε0 : 0 < ε0) (hk2 : 2 ≤ k)
    (hk : 6 + 4 * ε0 ≤ k * ε0) :
    C ^ 3 * S ^ 2 * Real.sqrt S *
      (D ^ (1 - (k : ℝ) * (1 - ε0)) * (D / X ^ (2 * ε0)) ^ (k - 2)) ≤ D := by
  have hX0 : 0 < X := by linarith
  have hD0 : 0 < D := by linarith
  have hk' : ((k - 2 : ℕ) : ℝ) = k - 2 := by rw [Nat.cast_sub hk2]; norm_num
  have e1 : D ^ (1 - (k : ℝ) * (1 - ε0)) * (D / X ^ (2 * ε0)) ^ (k - 2) =
      D ^ ((k : ℝ) * ε0) / D * (X ^ (2 * ε0 * ((k : ℝ) - 2)))⁻¹ := by
    rw [div_pow, ← Real.rpow_natCast D, ← Real.rpow_natCast (X ^ (2 * ε0)), hk',
      ← Real.rpow_mul hX0.le, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc,
      ← Real.rpow_add hD0, ← Real.rpow_neg_one D, ← Real.rpow_add hD0]
    congr 2; ring
  rw [e1]
  have hCS : C ^ 3 * S ^ 2 * Real.sqrt S ≤ X ^ (6 : ℝ) := by
    have h1 : Real.sqrt S ≤ X := (Real.sqrt_le_sqrt hSX).trans
      (by rw [Real.sqrt_le_left (by linarith)]; nlinarith)
    have : C ^ 3 * S ^ 2 * Real.sqrt S ≤ X ^ 3 * X ^ 2 * X := by gcongr
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    nlinarith [show X ^ 3 * X ^ 2 * X = X ^ 6 by ring]
  have hDk : D ^ ((k : ℝ) * ε0) ≤ X ^ ((k : ℝ) * ε0) :=
    Real.rpow_le_rpow hD0.le hDX (by positivity)
  have hcomb : X ^ (6 : ℝ) * X ^ ((k : ℝ) * ε0) * (X ^ (2 * ε0 * ((k : ℝ) - 2)))⁻¹ ≤ 1 := by
    rw [← Real.rpow_add hX0, ← Real.rpow_neg hX0.le, ← Real.rpow_add hX0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hX (by nlinarith)
  have hp : 0 < (X ^ (2 * ε0 * ((k : ℝ) - 2)))⁻¹ := by positivity
  calc C ^ 3 * S ^ 2 * Real.sqrt S * (D ^ ((k : ℝ) * ε0) / D * (X ^ (2 * ε0 * ((k : ℝ) - 2)))⁻¹)
      ≤ X ^ (6 : ℝ) * (X ^ ((k : ℝ) * ε0) / D * (X ^ (2 * ε0 * ((k : ℝ) - 2)))⁻¹) := by
        gcongr
    _ = (X ^ (6 : ℝ) * X ^ ((k : ℝ) * ε0) * (X ^ (2 * ε0 * ((k : ℝ) - 2)))⁻¹) / D := by ring
    _ ≤ 1 / D := by gcongr
    _ ≤ D := by rw [div_le_iff₀ hD0]; nlinarith

lemma tail_total {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (hC : 1 ≤ C) (hD : 1 ≤ D) (hε0 : ε0 ≤ 1) (a : ℤ)
    (N R S : ℝ) (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 / 2 ≤ S) (b : ℕ → ℕ → ℕ → ℂ)
    (k : ℕ) (hk : 2 ≤ k) (H : ℕ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hHρ : ∀ m : ℕ, H < m → 4 * C * S / (2 * Real.pi * m) ≤ ρ) :
    ‖tailPart a C N R S b g H‖ ≤
      (2 * C * (4 * (B (Pi.single 1 k) * D ^ (1 - (k : ℝ) * (1 - ε0)) * ρ ^ (k - 2) *
        (4 * C * S) ^ 2))) * Real.sqrt (6 * N * R * S) *
        Real.sqrt (bTildeNormSq b N R S 1) := by
  have hBk := B_nonneg hg (Pi.single 1 k)
  set T := 4 * (B (Pi.single 1 k) * D ^ (1 - (k : ℝ) * (1 - ε0)) * ρ ^ (k - 2) *
        (4 * C * S) ^ 2)
  have hT : 0 ≤ T := by positivity
  unfold tailPart
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum fun r _ => (norm_sum_le _ _).trans
    (sum_le_sum fun s _ => (norm_sum_le _ _).trans
      (sum_le_sum fun n _ => (norm_mul _ _).le))) ?_
  refine sum_b_le N R S hN hR hS b _ (2 * C * T) (fun _ _ _ => norm_nonneg _) ?_ (by positivity)
  intro r hr s hs n hn
  refine (norm_sum_le _ _).trans ?_
  have hcard : (((Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => Nat.Coprime c r)).card : ℝ) ≤ 2 * C := by
    refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
    rw [Nat.card_Icc]; simp; exact Nat.floor_le (by linarith)
  refine (sum_le_card_nsmul _ _ T ?_).trans ?_
  · intro c hc
    rw [Finset.mem_filter, Finset.mem_Icc] at hc
    have hc0 : 0 < c := by omega
    have hcC : (c : ℝ) ≤ 2 * C := by
      have := Nat.floor_le (by linarith : (0:ℝ) ≤ 2 * C)
      exact (Nat.cast_le.mpr hc.1.2).trans this
    have hrs : Nat.Coprime r s := (Finset.mem_filter.mp hs).2
    replace hs := (Finset.mem_filter.mp hs).1
    have hsS : (s : ℝ) ≤ 2 * S := by
      simp only [dyadic, Finset.mem_Ioc] at hs
      exact (Nat.cast_le.mpr hs.2).trans (Nat.floor_le (by linarith))
    have hn0 : 0 < n := by rw [Finset.mem_Icc] at hn; omega
    have hr0 := mem_dyadic_pos hr
    have hs0 := mem_dyadic_pos hs
    have hsc : (s : ℝ) * c ≤ 4 * C * S := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
    have := tail_le hg hD hε0 a k hk c n r s hc0 hn0 hr0 hs0 H ρ hρ
      (fun m hm => (div_le_div_of_nonneg_right hsc (by positivity)).trans (hHρ m hm))
      (tail_summable hg hD hε0 a c n r s hc0 hn0 hr0 hs0 hrs hc.2 H)
    refine this.trans ?_
    simp only [T]
    gcongr
  · rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard hT

lemma block_le (q : ℂ) (K E u x Y Jsq : ℝ) (hE : 0 ≤ E) (hu : 0 ≤ u) (hY : 0 ≤ Y)
    (hq : ‖q‖ ≤ K * E * u * Real.sqrt x) (hx : u ^ 2 * x ≤ 16 * Y ^ 2 * Jsq) :
    ‖q‖ ≤ max K 0 * E * (4 * Y * Real.sqrt Jsq) := by
  have h1 : u * Real.sqrt x ≤ 4 * Y * Real.sqrt Jsq := by
    have e1 : u * Real.sqrt x = Real.sqrt (u ^ 2 * x) := by
      rw [Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq hu]
    have e2 : 4 * Y * Real.sqrt Jsq = Real.sqrt (16 * Y ^ 2 * Jsq) := by
      rw [Real.sqrt_mul (by positivity), show (16 : ℝ) * Y ^ 2 = (4 * Y) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [e1, e2]; exact Real.sqrt_le_sqrt hx
  have h2 : 0 ≤ u * Real.sqrt x := by positivity
  calc ‖q‖ ≤ K * E * u * Real.sqrt x := hq
    _ ≤ max K 0 * E * (u * Real.sqrt x) := by
        rw [mul_assoc (K * E)]; gcongr; exact le_max_left _ _
    _ ≤ _ := by gcongr

lemma card_Icc_filter_le (X : ℝ) (hX : 0 ≤ X) (p : ℕ → Prop) [DecidablePred p] :
    ((((Finset.Icc 1 ⌊X⌋₊)).filter p).card : ℝ) ≤ X := by
  refine (Nat.cast_le.mpr (card_filter_le _ _)).trans ?_
  rw [Nat.card_Icc]; simp; exact Nat.floor_le hX

lemma norm_g_le {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (c d n r s : ℕ) (hc : 0 < c) (hd : 0 < d) (hn : 0 < n)
    (hr : 0 < r) (hs : 0 < s) : ‖g ![(c : ℝ), d, n, r, s]‖ ≤ B 0 := by
  have hpos : ∀ i, 0 < (![(c : ℝ), d, n, r, s] : Fin 5 → ℝ) i := by
    intro i; fin_cases i <;> simp [hc, hd, hn, hr, hs]
  have := hg.2.2.2 0 _ hpos
  simpa [mixedPartial] using this

lemma trivial_le {C D ε0 : ℝ} {B : (Fin 5 → ℕ) → ℝ} {g : (Fin 5 → ℝ) → ℂ}
    (hg : Thm18Weight C D ε0 B g) (hC : 1 ≤ C) (hD : 1 ≤ D) (a : ℤ)
    (N R S : ℝ) (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 / 2 ≤ S) (b : ℕ → ℕ → ℕ → ℂ) :
    ‖quintSum a 1 0 0 C D N R S b g‖ ≤
      (2 * C * (2 * D * B 0)) * Real.sqrt (6 * N * R * S) *
        Real.sqrt (bTildeNormSq b N R S 1) := by
  have hB0 := B_nonneg hg 0
  unfold quintSum
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (sum_le_sum fun r _ => (norm_sum_le _ _).trans
    (sum_le_sum fun s _ => (norm_sum_le _ _).trans
      (sum_le_sum fun n _ => (norm_mul _ _).le))) ?_
  refine sum_b_le N R S hN hR hS b _ _ (fun _ _ _ => norm_nonneg _) ?_ (by positivity)
  intro r hr s hs n hn
  have hr0 := mem_dyadic_pos hr
  have hs0 := mem_dyadic_pos (Finset.mem_filter.mp hs).1
  have hn0 : 0 < n := by rw [Finset.mem_Icc] at hn; omega
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (2 * D * B 0) ?_).trans ?_
  · intro c hc
    rw [Finset.mem_filter, Finset.mem_Icc] at hc
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (B 0) ?_).trans ?_
    · intro d hd
      rw [Finset.mem_filter, Finset.mem_Icc] at hd
      rw [norm_mul, Kl.norm_eAdd, mul_one]
      exact norm_g_le hg c d n r s (by omega) (by omega) hn0 hr0 hs0
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_Icc_filter_le _ (by linarith) _) hB0
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (card_Icc_filter_le _ (by linarith) _) (by positivity)

lemma two_pow_half_le (L : ℕ) : (2 : ℝ) ^ L / 2 ≤ ((2 ^ L / 2 : ℕ) : ℝ) + 1 := by
  cases L with
  | zero => norm_num
  | succ l =>
    rw [show 2 ^ (l + 1) / 2 = 2 ^ l by rw [pow_succ]; omega, pow_succ]
    push_cast; linarith

lemma two_pow_le_of_min (L : ℕ) (Z : ℝ) (hZ : 0 ≤ Z) (h : ∀ i < L, (2 : ℝ) ^ i / 2 ≤ Z) :
    (2 : ℝ) ^ L ≤ 1 + 4 * Z := by
  cases L with
  | zero => norm_num; linarith
  | succ l =>
    have := h l (Nat.lt_succ_self l)
    rw [pow_succ]; linarith

set_option maxHeartbeats 2000000 in
/-- Main case `ε₀ ≤ 1/2`: the bound with `X' = 2X`. -/
lemma main_case (K0 : ℝ) (hK0 : 0 ≤ K0) (ε1 ε0 : ℝ) (hε1 : 0 < ε1) (hε0 : 0 < ε0)
    (hε0' : ε0 ≤ 1 / 2) (B : (Fin 5 → ℕ) → ℝ) (K : ℝ)
    (hK : ∀ C D N R S : ℝ, 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S → ε0 ≤ 1 / 2 →
      ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b → DyadicN N b →
      ∀ g : (Fin 5 → ℝ) → ℂ, Thm18Weight C D ε0 B g → IsProdWeight g →
      ∀ a : ℤ, a ≠ 0 → QuintCoprime a b → ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) →
      ∀ M : ℝ, 1 / 2 ≤ M →
        M ≤ C * S / D * (|(a : ℝ)| * C * D * N * R * S) ^ (2 * ε0) →
        ‖quintDual sgn a C M N R S b g‖ ≤
          K * (|(a : ℝ)| * C * D * N * R * S) ^ (ε1 + K0 * ε0) * (D / (C * S)) *
            Real.sqrt (lichtmanL1sq a C M N R S b * M))
    (Kz : ℝ) (hKz0 : 0 ≤ Kz)
    (hKz : ∀ C N R S : ℝ, 1 ≤ C → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S →
      ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b →
      ∀ a : ℤ, a ≠ 0 → ∀ W : ℝ, 0 ≤ W → ∀ w : ℕ → ℕ → ℕ → ℕ → ℂ,
        (∀ c n r s, 0 < c → 0 < n → 0 < r → 0 < s → ‖w c n r s‖ ≤ W / ((s : ℝ) * c)) →
        ‖∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
          ∑ n ∈ Finset.Icc 1 ⌊N⌋₊, b n r s *
            ∑ c ∈ (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => Nat.Coprime c r),
              w c n r s * kloosterman 0 (a * n) (s * c)‖ ≤
          Kz * (|(a : ℝ)| * C * N * R * S) ^ ε1 * W * Real.sqrt (N * R) *
            Real.sqrt (bTildeNormSq b N R S 1))
    (KL : ℝ) (hKL0 : 0 ≤ KL) (hKL : ∀ L : ℕ, (L : ℝ) ≤ KL * ((2 : ℝ) ^ L) ^ (ε1 / 3))
    (k : ℕ) (hk2 : 2 ≤ k) (hk : 6 + 4 * ε0 ≤ k * ε0)
    (C D N R S : ℝ) (hC : 1 ≤ C) (hD : 1 ≤ D) (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 / 2 ≤ S)
    (b : ℕ → ℕ → ℕ → ℂ) (hb : QuintSupport N R S b) (hbN : DyadicN N b) (g : (Fin 5 → ℝ) → ℂ)
    (hg : Thm18Weight C D ε0 B g) (hgp : IsProdWeight g) (a : ℤ) (ha : a ≠ 0) (hab : QuintCoprime a b) :
    ‖quintSum a 1 0 0 C D N R S b g‖ ≤
      (Kz * B 0 + 8 * (KL * 5 ^ (ε1 / 3)) * max K 0 +
        128 * Real.sqrt 6 * 2 ^ (k - 2) * B (Pi.single 1 k)) *
        (2 * (|(a : ℝ)| * C * D * N * R * S)) ^ (2 * ε1 + (K0 + 2) * ε0) *
        Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b) := by
  have hS0 : 0 < S := by linarith
  have hB0 := B_nonneg hg 0
  have hBk := B_nonneg hg (Pi.single 1 k)
  have ha1 : (1:ℝ) ≤ |(a:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha
  set P := |(a : ℝ)| * C * D * N * R with hPdef
  have hP1 : 1 ≤ P := by
    have h1 : 1 ≤ |(a:ℝ)| * C := one_le_mul_of_one_le_of_one_le ha1 hC
    have h2 : 1 ≤ |(a:ℝ)| * C * D := one_le_mul_of_one_le_of_one_le h1 hD
    have h3 : 1 ≤ |(a:ℝ)| * C * D * N := one_le_mul_of_one_le_of_one_le h2 hN
    exact one_le_mul_of_one_le_of_one_le h3 hR
  have hCP : C ≤ P := by
    have : C ≤ |(a:ℝ)| * C := le_mul_of_one_le_left (by linarith) ha1
    have : |(a:ℝ)| * C ≤ |(a:ℝ)| * C * D := le_mul_of_one_le_right (by positivity) hD
    have : |(a:ℝ)| * C * D ≤ |(a:ℝ)| * C * D * N := le_mul_of_one_le_right (by positivity) hN
    have : |(a:ℝ)| * C * D * N ≤ P := le_mul_of_one_le_right (by positivity) hR
    linarith
  have hDP : D ≤ P := by
    have : D ≤ |(a:ℝ)| * C * D := by
      have := mul_le_mul ha1 hC zero_le_one (by positivity)
      nlinarith
    have : |(a:ℝ)| * C * D ≤ |(a:ℝ)| * C * D * N := le_mul_of_one_le_right (by positivity) hN
    have : |(a:ℝ)| * C * D * N ≤ P := le_mul_of_one_le_right (by positivity) hR
    linarith
  set X := P * S with hXdef
  set X' := 2 * X with hX'def
  have hX0 : 0 < X := by positivity
  have hX'1 : 1 ≤ X' := by nlinarith
  have hXX' : X ≤ X' := by linarith
  have hPX' : P ≤ X' := by nlinarith
  have hSX' : S ≤ X' := by nlinarith
  have hCX' : C ≤ X' := hCP.trans hPX'
  have hDX' : D ≤ X' := hDP.trans hPX'
  set J := Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b) with hJdef
  have hJ := J_ge a C D N R S hC hD hN hR hS b
  have hb1 := bTilde_nonneg' b N R S 1
  have hJ0 : 0 ≤ J := Real.sqrt_nonneg _
  set Y := X ^ (2 * ε0) with hYdef
  set Y' := X' ^ (2 * ε0) with hY'def
  have hY'1 : 1 ≤ Y' := Real.one_le_rpow hX'1 (by positivity)
  have hY0 : 0 < Y := by positivity
  have hYY' : Y ≤ Y' := Real.rpow_le_rpow hX0.le hXX' (by positivity)
  have hY'Y : Y' ≤ 2 * Y := by
    rw [hY'def, hX'def, Real.mul_rpow (by norm_num) hX0.le]
    have : (2 : ℝ) ^ (2 * ε0) ≤ 2 := by
      calc (2 : ℝ) ^ (2 * ε0) ≤ 2 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    nlinarith
  have hY'X : Y' ≤ X' := by
    calc Y' ≤ X' ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX'1 (by linarith)
      _ = X' := Real.rpow_one X'
  set Z := C * S / D * Y with hZdef
  have hD0 : 0 < D := by linarith
  have hZ0 : 0 < Z := by positivity
  have hex : ∃ L : ℕ, Z < (2 : ℝ) ^ L / 2 := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * Z) (one_lt_two : (1 : ℝ) < 2)
    exact ⟨n, by linarith⟩
  classical
  set L := Nat.find hex with hLdef
  have hL1 : Z < (2 : ℝ) ^ L / 2 := Nat.find_spec hex
  have hL2 : ∀ i < L, (2 : ℝ) ^ i / 2 ≤ Z := fun i hi => not_lt.mp (Nat.find_min hex hi)
  clear_value L
  set H := 2 ^ L / 2 with hHdef
  rw [quintSum_split hg hD (by linarith) a N R S b H]
  -- zero frequency
  have hzero : ‖zeroPart a C N R S b g‖ ≤ Kz * B 0 * X' ^ ε1 * J := by
    have h := hKz C N R S hC hN hR hS b hb a ha (B 0 * D) (by positivity)
      (fun c n r s => dualWeight g 0 c 0 n r s)
      (fun c n r s hc hn hr hs => dualWeight_bound0 hg hD 0 c 0 n r s hc hn hr hs)
    have hle : (|(a : ℝ)| * C * N * R * S) ^ ε1 ≤ X' ^ ε1 := by
      apply Real.rpow_le_rpow (by positivity) _ hε1.le
      have : |(a : ℝ)| * C * N * R * S ≤ X := by
        rw [hXdef, hPdef]
        have : |(a : ℝ)| * C * N * R ≤ |(a : ℝ)| * C * D * N * R := by
          have h0 : 0 ≤ |(a : ℝ)| * C := by positivity
          have := mul_le_mul_of_nonneg_left hD h0
          nlinarith [mul_nonneg h0 (by positivity : (0:ℝ) ≤ N * R)]
        exact mul_le_mul_of_nonneg_right this hS0.le
      linarith
    unfold zeroPart zeroC
    refine h.trans ?_
    calc Kz * (|(a : ℝ)| * C * N * R * S) ^ ε1 * (B 0 * D) * Real.sqrt (N * R) *
          Real.sqrt (bTildeNormSq b N R S 1)
        = Kz * B 0 * (|(a : ℝ)| * C * N * R * S) ^ ε1 *
          (D * Real.sqrt (N * R) * Real.sqrt (bTildeNormSq b N R S 1)) := by ring
      _ ≤ Kz * B 0 * X' ^ ε1 * J := by gcongr
  -- main frequencies
  have hblock : ∀ sgn ∈ ({1, -1} : Finset ℤ), ∀ i ∈ range L,
      ‖quintDual sgn a C ((2 : ℝ) ^ i / 2) N R S b g‖ ≤
        max K 0 * X' ^ (ε1 + K0 * ε0) * (4 * Y' * J) := by
    intro sgn hsgn i hi
    have hsgn' : sgn = 1 ∨ sgn = -1 := by simpa using hsgn
    have hM : (1 : ℝ) / 2 ≤ (2 : ℝ) ^ i / 2 := by
      have : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
      linarith
    have hMZ := hL2 i (Finset.mem_range.mp hi)
    have hq := hK C D N R S hC hD hN hR hS hε0' b hb hbN g hg hgp a ha hab sgn hsgn' _ hM hMZ
    have hx := numerics a ha C D N R S hC hD hN hR hS b ((2 : ℝ) ^ i / 2) Y'
      (by positivity) hY'1 (hMZ.trans (by rw [hZdef]; gcongr))
    have := block_le _ K _ _ _ Y' _ (by positivity) (by positivity) (by positivity) hq hx
    refine this.trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hX0.le hXX' (by positivity)) (le_max_right _ _)) (by positivity)
  have hmain : ‖mainPart a C N R S b g H‖ ≤
      2 * L * (max K 0 * X' ^ (ε1 + K0 * ε0) * (4 * Y' * J)) := by
    rw [hHdef, mainPart_eq]
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (sum_le_sum fun sgn hsgn => (norm_sum_le _ _).trans
      (sum_le_sum fun i hi => hblock sgn hsgn i hi)) ?_
    simp only [sum_const, card_range, nsmul_eq_mul]
    rw [Finset.card_pair (by norm_num : (1 : ℤ) ≠ -1)]
    push_cast; ring_nf; rfl
  have hLb : (L : ℝ) ≤ KL * 5 ^ (ε1 / 3) * X' ^ ε1 := by
    refine (hKL L).trans ?_
    rw [mul_assoc]
    gcongr
    have h2L := two_pow_le_of_min L Z hZ0.le hL2
    have hZX : Z ≤ X' ^ 3 := by
      rw [hZdef]
      calc C * S / D * Y ≤ C * S * Y := by
            gcongr; exact div_le_self (by positivity) hD
        _ ≤ X' * X' * X' := by gcongr; exact hYY'.trans hY'X
        _ = X' ^ 3 := by ring
    have h5 : (2 : ℝ) ^ L ≤ 5 * X' ^ 3 := by
      have : (1 : ℝ) ≤ X' ^ 3 := one_le_pow₀ hX'1
      linarith
    calc ((2 : ℝ) ^ L) ^ (ε1 / 3) ≤ (5 * X' ^ 3) ^ (ε1 / 3) :=
          Real.rpow_le_rpow (by positivity) h5 (by positivity)
      _ = 5 ^ (ε1 / 3) * X' ^ ε1 := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            show X' ^ 3 = X' ^ ((3 : ℕ) : ℝ) by rw [Real.rpow_natCast],
            ← Real.rpow_mul (by positivity)]
          congr 2; push_cast; ring
  -- tail
  have hHρ : ∀ m : ℕ, H < m → 4 * C * S / (2 * Real.pi * m) ≤ 2 * D / Y' := by
    intro m hm
    have hm1 : ((H : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast hm
    have hZm : Z < m := by
      have := two_pow_half_le L
      rw [← hHdef] at this
      linarith
    have hm0 : (0 : ℝ) < m := lt_of_lt_of_le hZ0 hZm.le
    have hpi := Real.pi_gt_three
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hDm : C * S * Y < D * m := by
      have := hZm; rw [hZdef] at this
      rw [div_mul_eq_mul_div, div_lt_iff₀ hD0] at this; linarith
    have hCS : 0 ≤ C * S := by positivity
    have h1 : 4 * C * S * Y' ≤ 8 * (C * S * Y) := by
      nlinarith [mul_le_mul_of_nonneg_left hY'Y hCS]
    have h3 : 8 * (D * m) ≤ 2 * D * (2 * Real.pi * m) := by
      have : 0 ≤ D * m := by positivity
      nlinarith
    linarith
  have htail : ‖tailPart a C N R S b g H‖ ≤
      128 * Real.sqrt 6 * 2 ^ (k - 2) * B (Pi.single 1 k) * J := by
    have h := tail_total hg hC hD (by linarith) a N R S hN hR hS b k hk2 H (2 * D / Y')
      (by positivity) hHρ
    have hnum := tail_numeric X' C S D ε0 k hX'1 hC hCX' hS0 hSX' hD hDX' hε0 hk2 hk
    refine h.trans ?_
    have e1 : Real.sqrt (6 * N * R * S) = Real.sqrt 6 * Real.sqrt S * Real.sqrt (N * R) := by
      rw [show 6 * N * R * S = 6 * S * (N * R) by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity)]
    have e2 : (2 * D / Y') ^ (k - 2) = 2 ^ (k - 2) * (D / Y') ^ (k - 2) := by
      rw [mul_div_assoc, mul_pow]
    rw [e1, e2]
    set Dp := D ^ (1 - (k : ℝ) * (1 - ε0))
    calc 2 * C * (4 * (B (Pi.single 1 k) * Dp * (2 ^ (k - 2) * (D / Y') ^ (k - 2)) *
          (4 * C * S) ^ 2)) * (Real.sqrt 6 * Real.sqrt S * Real.sqrt (N * R)) *
          Real.sqrt (bTildeNormSq b N R S 1)
        = 128 * Real.sqrt 6 * 2 ^ (k - 2) * B (Pi.single 1 k) *
          (C ^ 3 * S ^ 2 * Real.sqrt S * (Dp * (D / Y') ^ (k - 2))) *
          Real.sqrt (N * R) * Real.sqrt (bTildeNormSq b N R S 1) := by ring
      _ ≤ 128 * Real.sqrt 6 * 2 ^ (k - 2) * B (Pi.single 1 k) * D *
          Real.sqrt (N * R) * Real.sqrt (bTildeNormSq b N R S 1) := by gcongr
      _ = 128 * Real.sqrt 6 * 2 ^ (k - 2) * B (Pi.single 1 k) *
          (D * Real.sqrt (N * R) * Real.sqrt (bTildeNormSq b N R S 1)) := by ring
      _ ≤ _ := by gcongr
  -- combine
  set e := 2 * ε1 + (K0 + 2) * ε0
  have hXe : 1 ≤ X' ^ e := Real.one_le_rpow hX'1 (by positivity)
  have hz' : X' ^ ε1 ≤ X' ^ e :=
    Real.rpow_le_rpow_of_exponent_le hX'1 (by nlinarith)
  have hm' : (L : ℝ) * (X' ^ (ε1 + K0 * ε0) * Y') ≤ KL * 5 ^ (ε1 / 3) * X' ^ e := by
    have hX'0 : 0 < X' := by linarith
    have : X' ^ ε1 * (X' ^ (ε1 + K0 * ε0) * Y') = X' ^ e := by
      rw [hY'def, ← Real.rpow_add hX'0, ← Real.rpow_add hX'0]; congr 1; ring
    calc (L : ℝ) * (X' ^ (ε1 + K0 * ε0) * Y') ≤
        KL * 5 ^ (ε1 / 3) * X' ^ ε1 * (X' ^ (ε1 + K0 * ε0) * Y') := by gcongr
      _ = _ := by rw [mul_assoc, this]
  have hK' : 0 ≤ max K 0 := le_max_right _ _
  calc ‖zeroPart a C N R S b g + mainPart a C N R S b g H + tailPart a C N R S b g H‖
      ≤ ‖zeroPart a C N R S b g‖ + ‖mainPart a C N R S b g H‖ + ‖tailPart a C N R S b g H‖ :=
        norm_add₃_le
    _ ≤ Kz * B 0 * X' ^ ε1 * J + 2 * L * (max K 0 * X' ^ (ε1 + K0 * ε0) * (4 * Y' * J)) +
          128 * Real.sqrt 6 * 2 ^ (k - 2) * B (Pi.single 1 k) * J := by gcongr
    _ = Kz * B 0 * X' ^ ε1 * J + 8 * max K 0 * ((L : ℝ) * (X' ^ (ε1 + K0 * ε0) * Y')) * J +
          128 * Real.sqrt 6 * 2 ^ (k - 2) * B (Pi.single 1 k) * J := by ring
    _ ≤ Kz * B 0 * X' ^ e * J + 8 * max K 0 * (KL * 5 ^ (ε1 / 3) * X' ^ e) * J +
          128 * Real.sqrt 6 * 2 ^ (k - 2) * B (Pi.single 1 k) * X' ^ e * J := by
        have t1 : Kz * B 0 * X' ^ ε1 * J ≤ Kz * B 0 * X' ^ e * J := by gcongr
        have t2 : 8 * max K 0 * ((L : ℝ) * (X' ^ (ε1 + K0 * ε0) * Y')) * J ≤
            8 * max K 0 * (KL * 5 ^ (ε1 / 3) * X' ^ e) * J := by gcongr
        have t3 : 128 * Real.sqrt 6 * 2 ^ (k - 2) * B (Pi.single 1 k) * J ≤
            128 * Real.sqrt 6 * 2 ^ (k - 2) * B (Pi.single 1 k) * X' ^ e * J := by
          have : 0 ≤ 128 * Real.sqrt 6 * 2 ^ (k - 2) * B (Pi.single 1 k) * J := by positivity
          nlinarith
        linarith
    _ = _ := by ring

lemma X_facts (a : ℤ) (ha : a ≠ 0) (C D N R S : ℝ) (hC : 1 ≤ C) (hD : 1 ≤ D) (hN : 1 ≤ N)
    (hR : 1 ≤ R) (hS : 1 / 2 ≤ S) :
    1 ≤ 2 * (|(a : ℝ)| * C * D * N * R * S) ∧ C ≤ 2 * (|(a : ℝ)| * C * D * N * R * S) ∧
      S ≤ 2 * (|(a : ℝ)| * C * D * N * R * S) := by
  have ha1 : (1:ℝ) ≤ |(a:ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ha
  have hP1 : 1 ≤ |(a:ℝ)| * C * D * N * R := by
    have h1 : 1 ≤ |(a:ℝ)| * C := one_le_mul_of_one_le_of_one_le ha1 hC
    have h2 : 1 ≤ |(a:ℝ)| * C * D := one_le_mul_of_one_le_of_one_le h1 hD
    have h3 : 1 ≤ |(a:ℝ)| * C * D * N := one_le_mul_of_one_le_of_one_le h2 hN
    exact one_le_mul_of_one_le_of_one_le h3 hR
  have hCP : C ≤ |(a:ℝ)| * C * D * N * R := by
    have : C ≤ |(a:ℝ)| * C := le_mul_of_one_le_left (by linarith) ha1
    have : |(a:ℝ)| * C ≤ |(a:ℝ)| * C * D := le_mul_of_one_le_right (by positivity) hD
    have : |(a:ℝ)| * C * D ≤ |(a:ℝ)| * C * D * N := le_mul_of_one_le_right (by positivity) hN
    have : |(a:ℝ)| * C * D * N ≤ |(a:ℝ)| * C * D * N * R :=
      le_mul_of_one_le_right (by positivity) hR
    linarith
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem thm18Q1_of_thm102 (h : LichtmanThm102) : LichtmanThm18Q1Dy := by
  obtain ⟨K0, hK0, h⟩ := h
  refine ⟨K0 + 3, by linarith, fun ε hε ε0 hε0 B => ?_⟩
  have hε1 : 0 < ε / 2 := by positivity
  obtain ⟨K, hK⟩ := h (ε / 2) hε1 ε0 hε0 B
  obtain ⟨Kz, hKz0, hKz⟩ := zero_part_le hε1
  obtain ⟨KL, hKL0, hKL⟩ := nat_le_two_pow_rpow (δ := ε / 2 / 3) (by positivity)
  set k : ℕ := ⌈8 / ε0⌉₊ + 4 with hkdef
  have hk2 : 2 ≤ k := by omega
  have hk : 6 + 4 * ε0 ≤ k * ε0 := by
    have h1 : 8 / ε0 ≤ (⌈8 / ε0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (k : ℝ) = ⌈8 / ε0⌉₊ + 4 := by rw [hkdef]; push_cast; ring
    have h3 : 8 / ε0 * ε0 = 8 := by field_simp
    rw [h2]; nlinarith
  set e := ε + (K0 + 3) * ε0 with hedef
  set Cm := Kz * |B 0| + 8 * (KL * 5 ^ (ε / 2 / 3)) * max K 0 +
    128 * Real.sqrt 6 * 2 ^ (k - 2) * |B (Pi.single 1 k)|
  refine ⟨(2 : ℝ) ^ e * (Cm + 4 * Real.sqrt 6 * |B 0|), ?_⟩
  intro C D N R S hC hD hN hR hS b hb hbN g hg hgp a ha hab
  simp only [Nat.cast_one, mul_one, Real.one_rpow]
  have hB0 := B_nonneg hg 0
  have hBk := B_nonneg hg (Pi.single 1 k)
  have hCmE : Cm = Kz * B 0 + 8 * (KL * 5 ^ (ε / 2 / 3)) * max K 0 +
      128 * Real.sqrt 6 * 2 ^ (k - 2) * B (Pi.single 1 k) := by
    simp only [Cm, abs_of_nonneg hB0, abs_of_nonneg hBk]
  rw [abs_of_nonneg hB0]
  obtain ⟨hX1, hCX, hSX⟩ := X_facts a ha C D N R S hC hD hN hR hS
  set X := |(a : ℝ)| * C * D * N * R * S with hXdef
  have hX0 : 0 ≤ X := by linarith
  have h2X : (2 * X) ^ e = 2 ^ e * X ^ e := Real.mul_rpow (by norm_num) hX0
  set J := Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b)
  have hJ0 : 0 ≤ J := Real.sqrt_nonneg _
  have hCm : 0 ≤ Cm := by positivity
  have hfin : ‖quintSum a 1 0 0 C D N R S b g‖ ≤
      (Cm + 4 * Real.sqrt 6 * B 0) * (2 * X) ^ e * J := by
    by_cases hε0' : ε0 ≤ 1 / 2
    · have hm := main_case K0 hK0 (ε / 2) ε0 hε1 hε0 hε0' B K hK Kz hKz0 hKz KL hKL0 hKL k
        hk2 hk C D N R S hC hD hN hR hS b hb hbN g hg hgp a ha hab
      have hle : (2 * X) ^ (2 * (ε / 2) + (K0 + 2) * ε0) ≤ (2 * X) ^ e :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by rw [hedef]; nlinarith)
      refine hm.trans ?_
      have : 0 ≤ 4 * Real.sqrt 6 * B 0 * (2 * X) ^ e * J := by positivity
      calc _ ≤ Cm * (2 * X) ^ e * J := by rw [hCmE]; gcongr
        _ ≤ _ := by nlinarith
    · push Not at hε0'
      have ht := trivial_le hg hC hD a N R S hN hR hS b
      have hJ := J_ge a C D N R S hC hD hN hR hS b
      have hS0 : 0 < S := by linarith
      have e1 : Real.sqrt (6 * N * R * S) = Real.sqrt 6 * Real.sqrt S * Real.sqrt (N * R) := by
        rw [show 6 * N * R * S = 6 * S * (N * R) by ring, Real.sqrt_mul (by positivity),
          Real.sqrt_mul (by positivity)]
      have hCS : C * Real.sqrt S ≤ (2 * X) ^ e := by
        have h32 : (2 * X) ^ ((3 : ℝ) / 2) ≤ (2 * X) ^ e :=
          Real.rpow_le_rpow_of_exponent_le hX1 (by rw [hedef]; nlinarith)
        refine le_trans ?_ h32
        rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith),
          Real.rpow_one, ← Real.sqrt_eq_rpow]
        exact mul_le_mul hCX (Real.sqrt_le_sqrt hSX) (Real.sqrt_nonneg _) (by linarith)
      refine ht.trans ?_
      rw [e1]
      calc 2 * C * (2 * D * B 0) * (Real.sqrt 6 * Real.sqrt S * Real.sqrt (N * R)) *
            Real.sqrt (bTildeNormSq b N R S 1)
          = 4 * Real.sqrt 6 * B 0 * (C * Real.sqrt S) *
            (D * Real.sqrt (N * R) * Real.sqrt (bTildeNormSq b N R S 1)) := by ring
        _ ≤ 4 * Real.sqrt 6 * B 0 * (2 * X) ^ e * J := by gcongr
        _ ≤ _ := by
          have : 0 ≤ Cm * (2 * X) ^ e * J := by positivity
          nlinarith
  refine hfin.trans (le_of_eq ?_)
  rw [h2X]; ring

end Compl
end Goldbach1745928.V7.Spectral
