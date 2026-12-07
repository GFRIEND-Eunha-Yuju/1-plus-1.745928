import Goldbach1745928.V7.Lichtman.Lemma51Final3

/-!
# Lemma 5.1, step E (part 4): the chain `W₂ ← Cauchy–Schwarz ← fibres ← pieces`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

theorem norm_lPrime_le (l : ℕ → ℂ) (hl : ∀ s, ‖l s‖ ≤ 1) {S : ℝ} (hS : 0 < S) (s : ℕ) :
    ‖lPrime l S s‖ ≤ 1 := by
  unfold lPrime
  split_ifs with h
  · have hs := (mem_dyadic hS.le).mp h
    have hs0 : (0 : ℝ) < s := by linarith [hs.1]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have : S / s ≤ 1 := by rw [div_le_one hs0]; exact hs.1.le
    have := hl s
    nlinarith [norm_nonneg (l s), (by positivity : (0:ℝ) ≤ S / s)]
  · simp

/-- **General outer form of the chain** (Cauchy–Schwarz over `o`, fibres, smooth pieces). -/
theorem outer_core (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℂ) (l : ℕ → ℂ) (η : ℤ → ℂ)
    (a : ℤ) {d : ℕ} (hd : 1 ≤ d) {N Q Q' R S H B₂ Cl x L T Φ : ℝ} {𝒩 : Set (ℕ × ℕ)}
    (hx : 1 < x) (hN : 1 ≤ N) (hQ : 1 / 2 ≤ Q) (hQN : Q ≤ N) (hQ' : Q' ≤ 2 * Q) (hR : 1 / 2 ≤ R) (hNR : 1 ≤ N * R)
    (hS : 1 ≤ S) (hT0 : 0 ≤ T) (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hL : 8 * (N * R * S) ≤ L)
    (hw : ∀ o ∈ oBox a N Q Q' R S, ‖w o‖ ≤ 1 / (R ^ 2 * S ^ 2 * Q))
    (hsupp : ∀ o, w o ≠ 0 → outerO a d N B₂ Cl x 𝒩 o)
    (hΦ : ∀ i < 4, ∀ j < 6,
      |W4 l η a S H (N / Q) (pieceT (⌊N * R⌋₊ + 1) i) (pieceT (⌊N * R * S⌋₊ + 1) j)| ≤
        Φ * (N ^ 2 * R ^ 2 * S ^ 3)) :
    ‖lemma51Outer w l η a d N Q Q' R S H‖ ^ 2 ≤ 3072 * (T ^ 3 * Φ) * (N ^ 2 / Q) ^ 2 := by
  have hQ0 : 0 < Q := by linarith
  have hR0 : 0 < R := by linarith
  have hS0 : 0 < S := by linarith
  set O := (oBox a N Q Q' R S).filter (outerO a d N B₂ Cl x 𝒩)
  set I : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℝ := fun o =>
    ‖lemma51Ieta l η a (fbc d o).1 (fbc d o).2.1 (fbc d o).2.2 S H‖
  have hD : 0 < R ^ 2 * S ^ 2 * Q := by positivity
  have h1 : ‖lemma51Outer w l η a d N Q Q' R S H‖ ≤ (∑ o ∈ O, I o) / (R ^ 2 * S ^ 2 * Q) := by
    unfold lemma51Outer
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_le_sum (fun o ho => ?_)
    rw [norm_mul]
    by_cases hwo : w o = 0
    · rw [hwo, norm_zero, zero_mul]; split_ifs
      · positivity
      · exact le_rfl
    · rw [if_pos (hsupp o hwo)]
      calc _ ≤ 1 / (R ^ 2 * S ^ 2 * Q) * I o := mul_le_mul_of_nonneg_right (hw o ho) (norm_nonneg _)
        _ = _ := by ring
  have h2 := sq_sum_le_card_mul_sum_sq (s := O) (f := I)
  have hO := card_O_le a d N Q Q' R S B₂ Cl x 𝒩 hN hQ hQN hQ' hR hS
  have hsum := sumO_le_W4 l η (a := a) (B₂ := B₂) (Cl := Cl) (𝒩 := 𝒩) (Q' := Q')
    (H := H) hd hx hN hQ hR hNR hS hT0 hT hL
  have hW4 : ∑ i ∈ range 4, ∑ j ∈ range 6,
      W4 l η a S H (N / Q) (pieceT (⌊N * R⌋₊ + 1) i) (pieceT (⌊N * R * S⌋₊ + 1) j) ≤
      24 * (Φ * (N ^ 2 * R ^ 2 * S ^ 3)) := by
    calc _ ≤ ∑ i ∈ range 4, ∑ j ∈ range 6, Φ * (N ^ 2 * R ^ 2 * S ^ 3) := by
          refine Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => ?_))
          exact (le_abs_self _).trans (hΦ i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj))
      _ = _ := by simp; ring
  have hSig : ∑ o ∈ O, I o ^ 2 ≤ T ^ 3 * (24 * (Φ * (N ^ 2 * R ^ 2 * S ^ 3))) :=
    hsum.trans (mul_le_mul_of_nonneg_left hW4 (by positivity))
  have hS0' : 0 ≤ ∑ o ∈ O, I o ^ 2 := by positivity
  calc ‖lemma51Outer w l η a d N Q Q' R S H‖ ^ 2
      ≤ ((∑ o ∈ O, I o) / (R ^ 2 * S ^ 2 * Q)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (∑ o ∈ O, I o) ^ 2 / (R ^ 2 * S ^ 2 * Q) ^ 2 := by rw [div_pow]
    _ ≤ (O.card * ∑ o ∈ O, I o ^ 2) / (R ^ 2 * S ^ 2 * Q) ^ 2 := by gcongr
    _ ≤ ((128 * N ^ 2 * R ^ 2 * S) * (T ^ 3 * (24 * (Φ * (N ^ 2 * R ^ 2 * S ^ 3))))) /
          (R ^ 2 * S ^ 2 * Q) ^ 2 := by
        gcongr
    _ = 3072 * (T ^ 3 * Φ) * (N ^ 2 / Q) ^ 2 := by field_simp; ring

theorem Iof_eq (l : ℕ → ℂ) (a : ℤ) (d : ℕ) (S H : ℝ) (o : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    Iof l a d S H o = lemma51Ieta l (fun _ => 1) a (fOf d o.1 o.2.2.2.2.1 o.2.2.2.2.2)
      (o.2.2.2.2.2 * o.2.1) (o.2.2.2.2.1 * o.2.2.1 * o.2.2.2.1) S H := by
  unfold Iof lemma51I lemma51Ieta
  simp only [one_mul]

/-- **The chain for `W₂` with `B₁ = 4RS`.** -/
theorem W2_core (α γ₁ l₁ γ₂ l₂ : ℕ → ℂ) (hα : ∀ n, ‖α n‖ ≤ 1) (hγ₁ : ∀ n, ‖γ₁ n‖ ≤ 1)
    (hγ₂ : ∀ n, ‖γ₂ n‖ ≤ 1) (hl₂ : ∀ n, ‖l₂ n‖ ≤ 1)
    (a : ℤ) {d : ℕ} (hd : 1 ≤ d) {N Q Q' R S H B₂ Cl x L T Φ : ℝ} {𝒩 : Set (ℕ × ℕ)}
    (hx : 1 < x) (hN : 1 ≤ N) (hQ : 1 / 2 ≤ Q) (hQN : Q ≤ N) (hQ' : Q' ≤ 2 * Q) (hR : 1 / 2 ≤ R) (hNR : 1 ≤ N * R)
    (hS : 1 ≤ S) (hT0 : 0 ≤ T) (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hL : 8 * (N * R * S) ≤ L)
    (hΦ : ∀ i < 4, ∀ j < 6,
      |W4 (lPrime l₁ S) (fun _ => 1) a S H (N / Q) (pieceT (⌊N * R⌋₊ + 1) i)
        (pieceT (⌊N * R * S⌋₊ + 1) j)| ≤ Φ * (N ^ 2 * R ^ 2 * S ^ 3)) :
    ‖lemma51W2 α γ₁ l₁ γ₂ l₂ a d N Q Q' R S H (4 * R * S) B₂ Cl x 𝒩‖ ^ 2 ≤
      3072 * (T ^ 3 * Φ) * (N ^ 2 / Q) ^ 2 := by
  have hQ0 : 0 < Q := by linarith
  have hR0 : 0 < R := by linarith
  have hS0 : 0 < S := by linarith
  have e : lemma51W2 α γ₁ l₁ γ₂ l₂ a d N Q Q' R S H (4 * R * S) B₂ Cl x 𝒩 =
      lemma51Outer (wOf α γ₁ γ₂ l₂ a d N S B₂ Cl x 𝒩) (lPrime l₁ S) (fun _ => 1) a d N Q Q' R S H := by
    rw [W2_eq_sum α γ₁ l₁ γ₂ l₂ a d N Q Q' R S H B₂ Cl x 𝒩 (by linarith) hQ0 hR0.le hS0]
    unfold lemma51Outer
    exact Finset.sum_congr rfl (fun o _ => by rw [Iof_eq])
  rw [e]
  refine outer_core _ _ _ a hd (B₂ := B₂) (Cl := Cl) (𝒩 := 𝒩) hx hN hQ hQN hQ' hR hNR hS hT0 hT hL (fun o ho => ?_) (fun o ho => ?_) hΦ
  · have := wOf_norm_le α γ₁ γ₂ l₂ a d N Q Q' R S B₂ Cl x 𝒩 hQ0 hR0 hS0 hα hγ₁ hγ₂ hl₂ o ho
    split_ifs at this
    · exact this
    · exact this.trans (by positivity)
  · by_contra hc
    apply ho
    unfold wOf csWeight
    exact if_neg hc

end

end Goldbach1745928.V7.Lichtman
