import Goldbach1745928.V7.Spectral.Thm102AssmDefs
import Goldbach1745928.V7.Spectral.Thm102Core
import Goldbach1745928.V7.Spectral.Thm102AssmReg2
import Goldbach1745928.V7.Spectral.Thm102AssmCS

/-!
# Thm 10.2 assembly: bound for one `(ℓ, r, s)` term (owner: yuju)

`blk_bound` applied to the term of `quintDual_sep`, after normalizing `psiT` (`psiT_normalized`),
with `Y = 3/Ẑ` and `X₀ = asX0`.
-/

noncomputable section

open Complex Finset ComplexConjugate
open scoped Classical

namespace Goldbach1745928.V7.Spectral
namespace Thm102S

lemma asCtx_basic {a : ℤ} {C D N R S ε0 M : ℝ} (h : AsCtx a C D N R S ε0 M) :
    1 ≤ |(a : ℝ)| ∧ 0 < C ∧ 0 < S ∧ 0 < R ∧ 0 < N ∧ 0 < M ∧
      2 * (|(a : ℝ)| * N * R * S) ≤ 2 * asX a C D N R S := by
  obtain ⟨ha, hC, hD, hN, hR, hS, -, -, hM, -⟩ := h
  have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by
    have : (1 : ℤ) ≤ |a| := Int.one_le_abs ha
    exact_mod_cast this
  refine ⟨ha1, by linarith, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have h0 : 0 ≤ |(a : ℝ)| * N * R * S := by
    have : 0 ≤ S := by linarith
    positivity
  have hCD : 1 ≤ C * D := one_le_mul_of_one_le_of_one_le hC hD
  unfold asX
  have : |(a : ℝ)| * N * R * S ≤ |(a : ℝ)| * N * R * S * (C * D) := le_mul_of_one_le_right h0 hCD
  nlinarith

lemma rs_mem_levels {R S : ℝ} (hR : 1 ≤ R) (hS : 1 / 2 ≤ S) {r s : ℕ} (hr : r ∈ dyadic R)
    (hs : s ∈ dyadic S) :
    r * s ∈ Ioc ⌊max (R * S) 1⌋₊ ⌊16 * max (R * S) 1⌋₊ := by
  obtain ⟨hr1, hr2⟩ := mem_dyadic_bounds (by linarith) hr
  obtain ⟨hs1, hs2⟩ := mem_dyadic_bounds (by linarith) hs
  have hrs1 : R * S < (r * s : ℕ) := by
    push_cast; exact mul_lt_mul'' hr1 hs1 (by linarith) (by linarith)
  have hrs2 : ((r * s : ℕ) : ℝ) ≤ 4 * (R * S) := by
    push_cast; nlinarith
  have hr2' : (2 : ℝ) ≤ r := by
    have : (1 : ℝ) < r := by linarith
    have : 1 < r := by exact_mod_cast this
    exact_mod_cast this
  have hs1' : (1 : ℝ) ≤ s := by
    have : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · subst h; simp at hs1; linarith
      · exact h
    exact_mod_cast this
  have hrs3 : (1 : ℝ) < (r * s : ℕ) := by push_cast; nlinarith
  rw [Finset.mem_Ioc]
  constructor
  · rcases le_total (R * S) 1 with h | h
    · rw [max_eq_right h, Nat.floor_one]; exact_mod_cast hrs3
    · rw [max_eq_left h]
      exact (Nat.floor_lt (by linarith)).2 hrs1
  · apply Nat.le_floor
    have : R * S ≤ max (R * S) 1 := le_max_left _ _
    linarith

lemma smoothDivisors_sub {a a' : ℤ} (h : a'.natAbs = a.natAbs) {N : ℝ} (hN : 0 ≤ N) :
    smoothDivisors a' (2 * (N / 2)) ⊆ smoothDivisors a (2 * N) := by
  intro n hn
  unfold smoothDivisors at *
  rw [Finset.mem_filter, Finset.mem_Icc] at *
  refine ⟨⟨hn.1.1, le_trans hn.1.2 (Nat.floor_le_floor (by linarith))⟩, h ▸ hn.2⟩

/-- `(1/(rs))`-normalized regular majorant at the `(r,s)` level of the block. -/
def tReg (Cb Cε e : ℝ) (a : ℤ) (C M N : ℝ) (ℓ r s : ℕ) (M' L : ℝ) : ℝ :=
  regBd Cb (Z0 a C M N r s * 2 ^ ℓ) Cε (1 / ((r * s : ℕ) : ℝ)) e M' L

lemma regBd_mono_Cb {Cb Cb' Z Cε μ e M ℓ : ℝ} (hCb : Cb ≤ Cb') (hZ : 0 ≤ Z) (hCε : 0 ≤ Cε)
    (hμ : 0 ≤ μ) (hM : 0 ≤ M) (hℓ : 0 ≤ ℓ) :
    regBd Cb Z Cε μ e M ℓ ≤ regBd Cb' Z Cε μ e M ℓ := by
  unfold regBd
  have : 0 < 1 + Z := by linarith
  have : 0 ≤ M ^ (1 + e) := Real.rpow_nonneg hM _
  have : 0 ≤ 1 + Z + μ * M ^ (1 + e) / (1 + Z) := by positivity
  have : 0 ≤ (1 + |Real.log Z|) * (1 + Z + μ * M ^ (1 + e) / (1 + Z)) * (Cε * ℓ) := by positivity
  nlinarith

/-- Absorbing the wave-10 log factor `L = 1 + |log Z| ≤ Lc · Yf` of the exceptional part. -/
lemma exc_log_absorb {c x1 y1 x1' y1' Cb Lc L Zz Yf E W : ℝ} (hc : 0 ≤ c) (hx1 : 0 ≤ x1)
    (hy1 : 0 ≤ y1) (hxx : x1 ≤ x1') (hyy : y1 ≤ y1') (hCb : 0 ≤ Cb) (hL0 : 0 ≤ L)
    (hL : L ≤ Lc * Yf) (hYf : 1 ≤ Yf) (hZz : 0 < 1 + Zz) (hE : 0 ≤ E) (hW : 0 ≤ W) :
    c * (3 * (Real.sqrt x1 * Real.sqrt y1) + Real.sqrt (4 * Cb * L / (1 + Zz) * E) *
        Real.sqrt (4 * Cb * L / (1 + Zz) * W)) ≤
      Yf * (c * (3 * (Real.sqrt x1' * Real.sqrt y1') +
        Real.sqrt (4 * (Cb * Lc) / (1 + Zz) * E) * Real.sqrt (4 * (Cb * Lc) / (1 + Zz) * W))) := by
  have hLc : 0 ≤ Lc := by
    by_contra h; push_neg at h; nlinarith
  set P := 4 * Cb / (1 + Zz) with hP
  have hP0 : 0 ≤ P := by positivity
  have key : ∀ L' : ℝ, 0 ≤ L' → Real.sqrt (4 * Cb * L' / (1 + Zz) * E) *
      Real.sqrt (4 * Cb * L' / (1 + Zz) * W) = L' * Real.sqrt (P * E * (P * W)) := by
    intro L' hL'
    rw [← Real.sqrt_mul (by positivity)]
    have : 4 * Cb * L' / (1 + Zz) * E * (4 * Cb * L' / (1 + Zz) * W) =
        L' ^ 2 * (P * E * (P * W)) := by rw [hP]; ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq hL']
  rw [key L hL0, show 4 * (Cb * Lc) = 4 * Cb * Lc by ring, key Lc hLc]
  have hQ := Real.sqrt_nonneg (P * E * (P * W))
  have h1 : Real.sqrt x1 * Real.sqrt y1 ≤ Real.sqrt x1' * Real.sqrt y1' :=
    mul_le_mul (Real.sqrt_le_sqrt hxx) (Real.sqrt_le_sqrt hyy) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)
  have h0 : 0 ≤ Real.sqrt x1 * Real.sqrt y1 := by positivity
  have h2 : L * Real.sqrt (P * E * (P * W)) ≤ Yf * (Lc * Real.sqrt (P * E * (P * W))) := by
    nlinarith
  have h3 : 3 * (Real.sqrt x1 * Real.sqrt y1) ≤ Yf * (3 * (Real.sqrt x1' * Real.sqrt y1')) := by
    nlinarith
  have := add_le_add h3 h2
  calc c * (3 * (Real.sqrt x1 * Real.sqrt y1) + L * Real.sqrt (P * E * (P * W)))
      ≤ c * (Yf * (3 * (Real.sqrt x1' * Real.sqrt y1')) +
          Yf * (Lc * Real.sqrt (P * E * (P * W)))) := mul_le_mul_of_nonneg_left this hc
    _ = _ := by ring

lemma log_Z_le {Z Zh : ℝ} (h0 : 0 < Zh) (h1 : Zh / 3 ≤ Z) (h2 : Z ≤ Zh) :
    1 + |Real.log Z| ≤ 3 + |Real.log Zh| := by
  have hZ : 0 < Z := lt_of_lt_of_le (by positivity) h1
  have u := Real.log_le_log hZ h2
  have l := Real.log_le_log (by positivity) h1
  rw [Real.log_div h0.ne' (by norm_num)] at l
  have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
  have := le_abs_self (Real.log Zh)
  have := neg_abs_le (Real.log Zh)
  rcases abs_cases (Real.log Z) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith

/-- **One term of `quintDual_sep`.** -/
theorem term_bound {Dsp : SpectralFamily} (hK : KuznetsovHyp Dsp) (hKS : KimSarnakHyp Dsp)
    (hABL : ABLFactorizationHyp Dsp) (hLS : SpectralLargeSieve Dsp) {e : ℝ} (he : 0 < e) :
    ∃ Cb Cε CA0 : ℝ, 0 ≤ Cb ∧ 0 ≤ Cε ∧ 0 ≤ CA0 ∧
    ∀ (a : ℤ) (C D N R S ε0 M : ℝ), AsCtx a C D N R S ε0 M →
    ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) → ∀ (j k : ℤ) (ℓ : ℕ), ℓ ≤ 2 →
    ∀ B : ℕ → ℕ → ℕ → ℂ, (∀ r s n, B r s n ≠ 0 → Int.gcd a ((r : ℤ) * s) = 1) →
    ∀ r ∈ dyadic R, ∀ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
    ‖(Real.sqrt r : ℂ) * blk r s (sgn * a) M N (phaseM j k) (B r s)
        (psiT (om * (k - j)) (Z0 a C M N r s * 2 ^ ℓ))‖ ≤
      Real.sqrt (2 * R) * (1 + |om * (k - j)|) ^ 2 * CA0 * (2 * asX a C D N R S) ^ (4 * e) *
        ∑ n'' ∈ smoothDivisors a (2 * N), (|(a : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
          (3 * (Real.sqrt (tReg Cb Cε e a C M N ℓ r s M
                (l2sq M (fun m => conj (eT (om * (j + k)) (Real.sqrt m))))) *
              Real.sqrt (tReg Cb Cε e a C M N ℓ r s (N / 2 / n'')
                (l2sq (N / 2 / n'') (pieceCoef (sgn * a) (B r s) n'')))) +
            Real.sqrt (4 * Cb / (1 + Z0 a C M N r s * 2 ^ ℓ) *
                excMq Dsp (r * s) (1 + 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n''))
                  M (om * (j + k))) *
              Real.sqrt (4 * Cb / (1 + Z0 a C M N r s * 2 ^ ℓ) *
                w91 Cε e r s (asX0 N R S n'') (N / 2 / n'')
                  (l2sq (N / 2 / n'') (pieceCoef (sgn * a) (B r s) n'')))) := by
  obtain ⟨Bχ, hBχ0, hψ⟩ := psiT_normalized
  obtain ⟨Cb0, Cε, CA0, hCb0, hCε, hCA0, hblk⟩ := blk_bound hK hKS hABL hLS Bχ e he
  obtain ⟨C1, -, hsum1⟩ := excM_sum_levels hK hKS hLS 1 one_pos
  set Lc : ℝ := 163 + 1 / e with hLc
  have hLc1 : 1 ≤ Lc := by have : 0 ≤ 1 / e := by positivity
                           linarith
  set Cb : ℝ := Cb0 * Lc with hCbdef
  have hCb : 0 ≤ Cb := by positivity
  have hCbCb : Cb0 ≤ Cb := le_mul_of_one_le_right hCb0 hLc1
  refine ⟨Cb, Cε, CA0, hCb, hCε, hCA0, ?_⟩
  intro a C D N R S ε0 M hctx sgn hsgn j k ℓ hℓ B hB r hr s hs
  -- the log factor of the exceptional part: `3 + |log Ẑ| ≤ Lc (2X)^{3e}`
  have hLg : 3 + |Real.log (Zh a C M N R S ℓ)| ≤ Lc * (2 * asX a C D N R S) ^ (3 * e) ∧
      0 < Zh a C M N R S ℓ := by
    obtain ⟨hC, hM, hN, hR, hS, hY1, -, -, hWY, hWY'⟩ := asCtx_facts hctx
    obtain ⟨hZW1, hZW2⟩ := Zh_sq_bounds a hC hM.le hN.le hR hS hℓ
    have hW0 : 0 < asW a C M N R S := by
      have ha0 : 0 < |(a : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hctx.1)
      unfold asW; positivity
    have hZ0 : 0 ≤ Zh a C M N R S ℓ := Zh_nonneg a hC hM.le hN.le hR hS ℓ
    have hZ : 0 < Zh a C M N R S ℓ := by
      rcases hZ0.lt_or_eq with h | h
      · exact h
      · rw [← h] at hZW1; norm_num at hZW1; linarith
    have hY3 : 0 < (2 * asX a C D N R S) ^ 3 := by positivity
    exact ⟨log_scale_le hY1 hZ he (by linarith)
      (by nlinarith [mul_le_mul_of_nonneg_right hZW1 hY3.le]), hZ⟩
  have hY1 : 1 ≤ 2 * asX a C D N R S := (asCtx_facts hctx).2.2.2.2.2.1
  obtain ⟨ha1, hC0, hS0, hR0, hN0, hM0, hX⟩ := asCtx_basic hctx
  obtain ⟨ha, hC, -, hN, hR, hS, -, -, hM, -⟩ := hctx
  rw [Finset.mem_filter] at hs
  obtain ⟨hs, hcop⟩ := hs
  obtain ⟨hr1, hr2⟩ := mem_dyadic_bounds hR0.le hr
  obtain ⟨hs1, hs2⟩ := mem_dyadic_bounds hS0.le hs
  have hr1' : 1 ≤ r := by
    have : (0 : ℝ) < r := by linarith
    exact_mod_cast this
  have hs1' : 1 ≤ s := by
    have : (0 : ℝ) < s := by linarith
    exact_mod_cast this
  have hsa : |((sgn * a : ℤ) : ℝ)| = |(a : ℝ)| := by
    rcases hsgn with h | h <;> subst h <;> simp
  have hsa' : (sgn * a).natAbs = a.natAbs := by
    rcases hsgn with h | h <;> subst h <;> simp
  have ha' : sgn * a ≠ 0 := by
    rcases hsgn with h | h <;> subst h <;> simp [ha]
  set τ' : ℝ := om * (k - j)
  set Z : ℝ := Z0 a C M N r s * 2 ^ ℓ with hZ
  have hZh0 := Zh_nonneg a hC0 hM0.le hN0.le hR0 hS0 ℓ
  obtain ⟨hZl, hZu⟩ := Z_bounds (ℓ := ℓ) hR0 hS0 hZh0 hr1 hr2 hs1 hs2
  have hZ0 : 0 < Z := by
    simp only [hZ, Z0, Pk]
    have : 0 < |(a : ℝ)| := by linarith
    have : (0 : ℝ) < s := by linarith
    have : (0 : ℝ) < r := by linarith
    positivity
  have hZhpos : 0 < Zh a C M N R S ℓ := lt_of_lt_of_le hZ0 hZu
  obtain ⟨hBB, hKT, hfun⟩ := hψ τ' Z hZ0
  set ψ₁ : ℝ → ℂ := fun x => (((1 + |τ'|) ^ 2)⁻¹ : ℝ) * psiT τ' Z x
  have hY : Z⁻¹ ≤ 3 / Zh a C M N R S ℓ := by
    rw [inv_eq_one_div, div_le_div_iff₀ hZ0 hZhpos]; linarith
  have hX0 : ∀ n, 1 ≤ asX0 N R S n := fun n => by
    unfold asX0; have : 0 ≤ R * S * n / N := by positivity
    linarith
  have hsumm := fun n'' (_ : n'' ∈ smoothDivisors (sgn * a) (2 * (N / 2))) =>
    (hsum1 (max (R * S) 1) (1 + 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n''))
      M (om * (j + k)) (le_max_right _ _)
      (by have : 0 ≤ 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n'') := by positivity
          linarith) hM).1 (r * s) (rs_mem_levels hR hS hr hs)
  have hgcd : Int.gcd (sgn * a) ((r : ℤ) * s) = Int.gcd a ((r : ℤ) * s) := by
    rw [Int.gcd_eq_natAbs, Int.gcd_eq_natAbs, hsa']
  by_cases hg : Int.gcd a ((r : ℤ) * s) = 1
  swap
  · -- `(a, rs) ≠ 1`: the block coefficients vanish, so the term is `0`.
    have hB0 : B r s = fun _ => 0 := funext fun n => by
      by_contra hn; exact hg (hB r s n hn)
    have h0 : blk r s (sgn * a) M N (phaseM j k) (B r s) (psiT τ' Z) = 0 := by
      simp [blk, hB0]
    rw [h0, mul_zero, norm_zero]
    have hXn : 0 ≤ 2 * asX a C D N R S := le_trans (by positivity) hX
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (by positivity))
      hCA0) (Real.rpow_nonneg hXn _)) (Finset.sum_nonneg fun _ _ => by positivity)
  have hb := hblk r s hr1' hs1' hcop (sgn * a) ha' (hgcd.trans hg) M N hM hN (om * (j + k)) (B r s) Z hZ0 ψ₁
    hBB hKT (3 / Zh a C M N R S ℓ) hY (asX0 N R S) hX0 hsumm
  have hblkeq : blk r s (sgn * a) M N (phaseM j k) (B r s) (psiT τ' Z) =
      (((1 + |τ'|) ^ 2 : ℝ) : ℂ) * blk r s (sgn * a) M N (fun m => eT (om * (j + k)) (Real.sqrt m))
        (B r s) ψ₁ := by
    rw [hfun]; exact blk_smul _ _ _ _ _ _ _ _ _
  rw [hblkeq, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]
  rw [hsa] at hb
  set Sig0 := ∑ n'' ∈ smoothDivisors a (2 * N), (|(a : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
          (3 * (Real.sqrt (tReg Cb Cε e a C M N ℓ r s M
                (l2sq M (fun m => conj (eT (om * (j + k)) (Real.sqrt m))))) *
              Real.sqrt (tReg Cb Cε e a C M N ℓ r s (N / 2 / n'')
                (l2sq (N / 2 / n'') (pieceCoef (sgn * a) (B r s) n'')))) +
            Real.sqrt (4 * Cb / (1 + Z0 a C M N r s * 2 ^ ℓ) *
                excMq Dsp (r * s) (1 + 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n''))
                  M (om * (j + k))) *
              Real.sqrt (4 * Cb / (1 + Z0 a C M N r s * 2 ^ ℓ) *
                w91 Cε e r s (asX0 N R S n'') (N / 2 / n'')
                  (l2sq (N / 2 / n'') (pieceCoef (sgn * a) (B r s) n''))))
  have hSig0 : 0 ≤ Sig0 := Finset.sum_nonneg fun _ _ => by positivity
  have hXn : 0 ≤ 2 * asX a C D N R S := le_trans (by positivity) hX
  set Yf : ℝ := (2 * asX a C D N R S) ^ (3 * e) with hYf
  have hYf1 : 1 ≤ Yf := Real.one_le_rpow hY1 (by positivity)
  have hLZ : 1 + |Real.log Z| ≤ Lc * Yf :=
    (log_Z_le hLg.2 hZl hZu).trans hLg.1
  have hZ1 : 0 < 1 + Z := by linarith
  have hsub : ∑ n'' ∈ smoothDivisors (sgn * a) (2 * (N / 2)), (|(a : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
          (3 * (Real.sqrt (regBd Cb0 Z Cε (1 / (r * s : ℕ)) e M
                (l2sq M (fun m => conj (eT (om * (j + k)) (Real.sqrt m))))) *
              Real.sqrt (regBd Cb0 Z Cε (1 / (r * s : ℕ)) e (N / 2 / n'')
                (l2sq (N / 2 / n'') (pieceCoef (sgn * a) (B r s) n'')))) +
            Real.sqrt (4 * Cb0 * (1 + |Real.log Z|) / (1 + Z) *
                excMq Dsp (r * s) (1 + 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n''))
                  M (om * (j + k))) *
              Real.sqrt (4 * Cb0 * (1 + |Real.log Z|) / (1 + Z) *
                w91 Cε e r s (asX0 N R S n'') (N / 2 / n'')
                  (l2sq (N / 2 / n'') (pieceCoef (sgn * a) (B r s) n'')))) ≤ Yf * Sig0 := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun n'' _ => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (smoothDivisors_sub hsa' hN0.le)
        (fun _ _ _ => by positivity))
    have hl : ∀ (L : ℝ) (A : ℕ → ℂ), 0 ≤ l2sq L A := fun L A => by unfold l2sq; positivity
    have hX0n : 0 ≤ 1 + 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n'') := by
      have : 0 ≤ 3 / Zh a C M N R S ℓ / Real.sqrt (asX0 N R S n'') := by positivity
      linarith
    exact exc_log_absorb (by positivity)
      (regBd_nonneg hCb0 hZ0.le hCε (by positivity) hM0.le (hl _ _))
      (regBd_nonneg hCb0 hZ0.le hCε (by positivity) (by positivity) (hl _ _))
      (regBd_mono_Cb hCbCb hZ0.le hCε (by positivity) hM0.le (hl _ _))
      (regBd_mono_Cb hCbCb hZ0.le hCε (by positivity) (by positivity) (hl _ _))
      hCb0 (by positivity) hLZ hYf1 hZ1 (excMq_nonneg _ _ hX0n _ _)
      (w91_nonneg' r s hCε (by unfold asX0; positivity) (by positivity) (hl _ _))
  have hpow : (|(a : ℝ)| * (N / 2) * r * s) ^ e ≤ (2 * asX a C D N R S) ^ e := by
    apply Real.rpow_le_rpow (by positivity)
    · have h1 : (r : ℝ) * s ≤ 2 * R * (2 * S) := mul_le_mul hr2 hs2 (by linarith) (by linarith)
      have h2 : 0 ≤ |(a : ℝ)| * (N / 2) := by positivity
      calc |(a : ℝ)| * (N / 2) * r * s = |(a : ℝ)| * (N / 2) * (r * s) := by ring
        _ ≤ |(a : ℝ)| * (N / 2) * (2 * R * (2 * S)) := mul_le_mul_of_nonneg_left h1 h2
        _ = 2 * (|(a : ℝ)| * N * R * S) := by ring
        _ ≤ _ := hX
    · linarith
  have hXe : (2 * asX a C D N R S) ^ e * Yf = (2 * asX a C D N R S) ^ (4 * e) := by
    rw [hYf, ← Real.rpow_add (by linarith)]; ring_nf
  have hbl : ‖blk r s (sgn * a) M N (fun m => eT (om * (j + k)) (Real.sqrt m)) (B r s) ψ₁‖ ≤
      CA0 * (2 * asX a C D N R S) ^ (4 * e) * Sig0 := by
    refine hb.trans ?_
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hpow hCA0) hsub
      (Finset.sum_nonneg fun _ _ => by positivity) (mul_nonneg hCA0 (Real.rpow_nonneg hXn _))
    refine h1.trans (le_of_eq ?_)
    rw [← hXe]; ring
  have hsr : Real.sqrt r ≤ Real.sqrt (2 * R) := Real.sqrt_le_sqrt hr2
  have hT : 0 ≤ (1 + |τ'|) ^ 2 := by positivity
  calc Real.sqrt r * ((1 + |τ'|) ^ 2 *
        ‖blk r s (sgn * a) M N (fun m => eT (om * (j + k)) (Real.sqrt m)) (B r s) ψ₁‖)
      ≤ Real.sqrt (2 * R) * ((1 + |τ'|) ^ 2 * (CA0 * (2 * asX a C D N R S) ^ (4 * e) * Sig0)) :=
        mul_le_mul hsr (mul_le_mul_of_nonneg_left hbl hT) (by positivity) (Real.sqrt_nonneg _)
    _ = _ := by ring

end Thm102S
end Goldbach1745928.V7.Spectral
