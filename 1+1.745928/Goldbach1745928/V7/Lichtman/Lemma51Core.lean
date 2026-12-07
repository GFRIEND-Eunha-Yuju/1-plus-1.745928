import Goldbach1745928.V7.Lichtman.Lemma51Final4

/-!
# Lemma 5.1: the composed bound, with all size facts as hypotheses
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real Goldbach1745928.V7.Spectral

noncomputable section

open scoped Classical

/-- The constant `A₃` of `Phi_bound`. -/
def A3c (A1 A2 c₀ Cst : ℝ) : ℝ :=
  A1 ^ 3 * (8112 * A1 * c₀ + 1820 * Cst * Real.sqrt (2560 * K2c c₀ * c₀ ^ 2 * A1 ^ 5 * A2))

/-- **From the piece bound to the bound for `W`.** -/
theorem core_from_Phi (α γ lam : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) (hγ : ∀ n, ‖γ n‖ ≤ 1)
    (hlam : ∀ n, ‖lam n‖ ≤ 1) (a : ℤ) {d : ℕ} (hd : 1 ≤ d) {𝒩 : Set (ℕ × ℕ)}
    {N Q Q' R S H B₁ B₂ Cl x T L u Kl Φ A : ℝ}
    (hN : 1 ≤ N) (hR : 1 / 2 ≤ R) (hNR : 1 ≤ N * R) (hS : 1 ≤ S) (hQ : 1 / 2 ≤ Q) (hQN : Q ≤ N)
    (hQ' : Q' ≤ 2 * Q) (hx : 1 < x) (hT0 : 0 ≤ T)
    (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hL8 : 8 * (N * R * S) ≤ L) (hΦ0 : 0 ≤ Φ)
    (hpiece : ∀ (l : ℕ → ℂ) (η : ℤ → ℂ), (∀ s, ‖l s‖ ≤ 1) → (∀ h, ‖η h‖ ≤ 1) → ∀ i < 4, ∀ j < 6,
      |W4 l η a S H (N / Q) (pieceT (⌊N * R⌋₊ + 1) i) (pieceT (⌊N * R * S⌋₊ + 1) j)| ≤
        Φ * (N ^ 2 * R ^ 2 * S ^ 3))
    (hu : 1 ≤ u) (hTΦ : T ^ 3 * Φ * u ^ 6450 ≤ A)
    (hlog : 3 + 2 * Real.log ((⌊2 * S⌋₊ + 1 : ℕ) : ℝ) ≤ Kl * u) :
    ‖lemma51W α γ lam a d N Q Q' R S H B₁ B₂ Cl x 𝒩‖ * u ^ 1000 ≤
      Kl * Real.sqrt (3072 * A) * (N ^ 2 / Q) := by
  have hu0 : 0 < u := by linarith
  have hQ0 : 0 < Q := by linarith
  have hS0 : 0 < S := by linarith
  have hA0 : 0 ≤ A := le_trans (by positivity) hTΦ
  have hTm0 : 0 ≤ Real.sqrt (3072 * A) * (N ^ 2 / Q) / u ^ 3225 := by positivity
  have hW2 : ∀ γ' l' : ℕ → ℂ, (∀ n, ‖γ' n‖ ≤ 1) → (∀ n, ‖l' n‖ ≤ 1) →
      ‖lemma51W2 α γ' l' (fun r => (starRingEnd ℂ) (γ r)) (fun s => (starRingEnd ℂ) (lam s))
        a d N Q Q' R S H (4 * R * S) B₂ Cl x 𝒩‖ ≤ Real.sqrt (3072 * A) * (N ^ 2 / Q) / u ^ 3225 := by
    intro γ' l' hγ' hl'
    have h2 := W2_core α γ' l' (fun r => (starRingEnd ℂ) (γ r)) (fun s => (starRingEnd ℂ) (lam s)) hα hγ' (fun n => by simpa using hγ n)
      (fun n => by simpa using hlam n) a hd (B₂ := B₂) (Cl := Cl) (𝒩 := 𝒩) (Q' := Q')
      hx hN hQ hQN hQ' hR hNR hS hT0 hT hL8
      (hpiece (lPrime l' S) (fun _ => 1) (norm_lPrime_le l' hl' hS0) (fun _ => by simp))
    have hw0 := norm_nonneg (lemma51W2 α γ' l' (fun r => (starRingEnd ℂ) (γ r))
      (fun s => (starRingEnd ℂ) (lam s)) a d N Q Q' R S H (4 * R * S) B₂ Cl x 𝒩)
    generalize ‖lemma51W2 α γ' l' (fun r => (starRingEnd ℂ) (γ r))
      (fun s => (starRingEnd ℂ) (lam s)) a d N Q Q' R S H (4 * R * S) B₂ Cl x 𝒩‖ = w at h2 hw0 ⊢
    refine (pow_le_pow_iff_left₀ hw0 hTm0 two_ne_zero).mp ?_
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith), le_div_iff₀ (by positivity), ← pow_mul]
    calc _ ≤ 3072 * (T ^ 3 * Φ) * (N ^ 2 / Q) ^ 2 * u ^ (3225 * 2) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 3072 * (T ^ 3 * Φ * u ^ 6450) * (N ^ 2 / Q) ^ 2 := by ring
      _ ≤ 3072 * A * (N ^ 2 / Q) ^ 2 := by gcongr
  rw [lemma51W_eq_W2]
  have hB := lemma51W2_remove_B1 α γ lam (fun r => (starRingEnd ℂ) (γ r))
    (fun s => (starRingEnd ℂ) (lam s)) a d N Q Q' R S H B₁ B₂ Cl x 𝒩 (by linarith) hS0.le _
    hγ hlam hW2
  have h1 := hB.trans (mul_le_mul_of_nonneg_right hlog hTm0)
  have hKl : 0 ≤ Kl := by
    have hl0 : 0 ≤ Real.log ((⌊2 * S⌋₊ + 1 : ℕ) : ℝ) := Real.log_nonneg (by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊2 * S⌋₊])
    by_contra h; push Not at h
    have : Kl * u < 0 := mul_neg_of_neg_of_pos h hu0
    linarith
  calc _ ≤ Kl * u * (Real.sqrt (3072 * A) * (N ^ 2 / Q) / u ^ 3225) * u ^ 1000 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Kl * Real.sqrt (3072 * A) * (N ^ 2 / Q) * (u ^ 1001 / u ^ 3225) := by ring
    _ ≤ Kl * Real.sqrt (3072 * A) * (N ^ 2 / Q) * 1 := by
        gcongr
        rw [div_le_one (by positivity)]
        exact pow_le_pow_right₀ hu (by norm_num)
    _ = _ := mul_one _

/-- **General outer form from the piece bound.** -/
theorem outer_from_Phi (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℂ) (l : ℕ → ℂ) (η : ℤ → ℂ)
    (hl : ∀ s, ‖l s‖ ≤ 1) (hη : ∀ h, ‖η h‖ ≤ 1) (a : ℤ) {d : ℕ} (hd : 1 ≤ d)
    {𝒩 : Set (ℕ × ℕ)} {N Q Q' R S H B₂ Cl x T L u Φ A : ℝ}
    (hN : 1 ≤ N) (hR : 1 / 2 ≤ R) (hNR : 1 ≤ N * R) (hS : 1 ≤ S) (hQ : 1 / 2 ≤ Q) (hQN : Q ≤ N)
    (hQ' : Q' ≤ 2 * Q) (hx : 1 < x) (hT0 : 0 ≤ T)
    (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hL8 : 8 * (N * R * S) ≤ L)
    (hw : ∀ o ∈ oBox a N Q Q' R S, ‖w o‖ ≤ 1 / (R ^ 2 * S ^ 2 * Q))
    (hsupp : ∀ o, w o ≠ 0 → outerO a d N B₂ Cl x 𝒩 o)
    (hpiece : ∀ (l : ℕ → ℂ) (η : ℤ → ℂ), (∀ s, ‖l s‖ ≤ 1) → (∀ h, ‖η h‖ ≤ 1) → ∀ i < 4, ∀ j < 6,
      |W4 l η a S H (N / Q) (pieceT (⌊N * R⌋₊ + 1) i) (pieceT (⌊N * R * S⌋₊ + 1) j)| ≤
        Φ * (N ^ 2 * R ^ 2 * S ^ 3))
    (hu : 1 ≤ u) (hTΦ : T ^ 3 * Φ * u ^ 6450 ≤ A) :
    ‖lemma51Outer w l η a d N Q Q' R S H‖ * u ^ 1000 ≤ Real.sqrt (3072 * A) * (N ^ 2 / Q) := by
  have hu0 : 0 < u := by linarith
  have hQ0 : 0 < Q := by linarith
  have hP : 0 < N ^ 2 * R ^ 2 * S ^ 3 := by positivity
  have hΦ0 : 0 ≤ Φ := by
    have := hpiece l η hl hη 0 (by norm_num) 0 (by norm_num)
    by_contra hc; push Not at hc
    have : Φ * (N ^ 2 * R ^ 2 * S ^ 3) < 0 := mul_neg_of_neg_of_pos hc hP
    linarith [abs_nonneg (W4 l η a S H (N / Q) (pieceT (⌊N * R⌋₊ + 1) 0)
      (pieceT (⌊N * R * S⌋₊ + 1) 0))]
  have hA0 : 0 ≤ A := le_trans (by positivity) hTΦ
  have h2 := outer_core w l η a hd (B₂ := B₂) (Cl := Cl) (𝒩 := 𝒩) (Q' := Q') (H := H)
    hx hN hQ hQN hQ' hR hNR hS hT0 hT hL8 hw hsupp (hpiece l η hl hη)
  have hw0 := norm_nonneg (lemma51Outer w l η a d N Q Q' R S H)
  generalize ‖lemma51Outer w l η a d N Q Q' R S H‖ = v at h2 hw0 ⊢
  have hR0 : 0 ≤ Real.sqrt (3072 * A) * (N ^ 2 / Q) := by positivity
  refine (pow_le_pow_iff_left₀ (by positivity) hR0 two_ne_zero).mp ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), ← pow_mul]
  have hu1 : u ^ (1000 * 2) ≤ u ^ 6450 := pow_le_pow_right₀ hu (by norm_num)
  calc v ^ 2 * u ^ (1000 * 2) ≤ (3072 * (T ^ 3 * Φ) * (N ^ 2 / Q) ^ 2) * u ^ 6450 := by
        gcongr
    _ = 3072 * (T ^ 3 * Φ * u ^ 6450) * (N ^ 2 / Q) ^ 2 := by ring
    _ ≤ 3072 * A * (N ^ 2 / Q) ^ 2 := by gcongr

/-- `Φ` of `W4_piece_scale`. -/
def PhiDef (T E G Cst Xe c₀ xε nsd Zr : ℝ) : ℝ :=
  8112 * T * E * G + 4 * (Cst * Xe *
    Real.sqrt (2560 * K2c c₀ * c₀ ^ 2 * T ^ 5 * E ^ 3 * xε * nsd * Zr))

theorem pieces_le {K0 εT ε0 : ℝ} (hK0 : 0 ≤ K0) (hεT : 0 ≤ εT) (hε01 : 0 < ε0)
    (hε1 : ε0 ≤ 1) {Cst : ℝ} (hCst : 0 ≤ Cst)
    (h18 : ∀ C D N R S : ℝ, 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S →
      ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b →
      ∀ g : (Fin 5 → ℝ) → ℂ, Thm18Weight C D ε0 lB g → IsProdWeight g →
      ∀ a : ℤ, a ≠ 0 → QuintCoprime a b →
        ‖quintSum a 1 0 0 C D N R S b g‖ ≤
          Cst * (|(a : ℝ)| * (1 : ℕ) * C * D * N * R * S) ^ (εT + K0 * ε0) *
            ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b))
    {a : ℤ} (ha : a ≠ 0) {N M Q R S H x T L E c₀ ε Z₂ Xmax : ℝ}
    (hN : 1 ≤ N) (hR : 1 / 2 ≤ R) (hNR : 1 ≤ N * R) (hS : 1 ≤ S) (hM : 0 < M) (hQ0 : 0 < Q) (hx : 1 ≤ x)
    (hε : 0 ≤ ε) (hc₀ : 0 ≤ c₀) (hE : 1 ≤ E)
    (hH0 : 0 ≤ H) (hHS : H ≤ S) (hH : H ≤ E * (Q * R ^ 2 * S ^ 2 / M))
    (hY1 : 1 ≤ N / Q * (4 * H * S)) (hY5 : N / Q * (4 * H * S) ≤ 5 * S ^ 2)
    (hT0 : 0 ≤ T) (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hLz : 4 * S ^ 2 ≤ L) (hL : 4 * H * S ≤ L) (hYL : 2 * (N / Q * (4 * H * S)) ≤ L)
    (hA : |(a : ℝ)| ≤ x * x ^ ε) (hxNM : x ≤ c₀ * (N * M))
    (hZ : (|(a : ℝ)| ^ ((7 : ℝ) / 32) + (N * R / S) ^ (2 * ((7 : ℝ) / 32))) *
      (N * R ^ 2 * S ^ 5 * Q) ≤ 2 * Z₂)
    (hX : ∀ Tb Tc : ℝ, 0 ≤ Tb → 0 ≤ Tc → Tb ≤ 8 * (N * R) → Tc ≤ 16 * (N * R * S) →
      |(a : ℝ)| * (4 / 5 * Tc) * (4 / 5 * Tb) * (N / Q * (4 * H * S)) * S ^ 2 ≤ Xmax)
    (l : ℕ → ℂ) (hl : ∀ s, ‖l s‖ ≤ 1) (η : ℤ → ℂ) (hη : ∀ h, ‖η h‖ ≤ 1) (i : ℕ) (hi : i < 4) (j : ℕ) (hj : j < 6) :
    |W4 l η a S H (N / Q) (pieceT (⌊N * R⌋₊ + 1) i) (pieceT (⌊N * R * S⌋₊ + 1) j)| ≤
      PhiDef T E (N * R ^ 2 * S / M) Cst (Xmax ^ (εT + K0 * ε0)) c₀ (x ^ ε)
        ((smoothDivisors a (2 * (N / Q * (4 * H * S)))).card) (Z₂ / x ^ 2) *
        (N ^ 2 * R ^ 2 * S ^ 3) := by
  have hNRS : 1 ≤ N * R * S := by nlinarith
  have hb2 : 2 ≤ ⌊N * R⌋₊ + 1 := by
    have := Nat.le_floor (n := 1) (by simpa using hNR); omega
  have hc2 : 2 ≤ ⌊N * R * S⌋₊ + 1 := by
    have := Nat.le_floor (n := 1) (by simpa using hNRS); omega
  have hTb := two_le_pieceT hb2 i
  have hTc := two_le_pieceT hc2 j
  have hTb' := pieceT_b_le hNR hi
  have hTc' := pieceT_c_le hNRS hj
  exact W4_piece_scale hK0 hεT hε01 hε1 hCst h18 l hl η hη ha hN hR hNR hS hM hQ0 hx hε hc₀ hE hH0
    hHS hH rfl hY1 hY5 hT0 hT hLz hL hYL hA hxNM le_rfl hZ hTb hTb' hTc hTc'
    (hX _ _ (by linarith) (by linarith) hTb' hTc')

end

end Goldbach1745928.V7.Lichtman
