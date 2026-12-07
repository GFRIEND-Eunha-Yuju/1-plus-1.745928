import Goldbach1745928.V7.Lichtman.Lemma51W4Bound
import Goldbach1745928.V7.Lichtman.Lemma51Count
import Goldbach1745928.V7.Lichtman.Lemma51Fiber

/-!
# Lemma 5.1, step D: covering by smooth pieces and `∑_O |I|² ≤ T³ ∑_{i,j} W₄(T_i, T'_j)`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- Piece scales `T_i = (20/19) b₀ (3/2)^i`. -/
def pieceT (b0 : ℕ) (i : ℕ) : ℝ := 20 / 19 * b0 * (3 / 2) ^ i

theorem cover_sum_ge_one {b0 : ℕ} (hb0 : 1 ≤ b0) (k : ℕ) {b : ℕ} (hb1 : b0 ≤ b)
    (hb2 : (b : ℝ) < b0 * (3 / 2) ^ k) :
    1 ≤ ∑ i ∈ range k, bumpT (pieceT b0 i) b := by
  induction k with
  | zero => simp at hb2; exact absurd (by exact_mod_cast hb1) (not_le.mpr hb2)
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases h : (b : ℝ) < b0 * (3 / 2) ^ k
    · have := ih h
      have := bumpT_nonneg (pieceT b0 k) b
      linarith
    · push Not at h
      have hb0' : (1 : ℝ) ≤ b0 := by exact_mod_cast hb0
      have hT : 0 < pieceT b0 k := by unfold pieceT; positivity
      have h1 : bumpT (pieceT b0 k) b = 1 := by
        refine bumpT_eq_one hT ?_ ?_
        · unfold pieceT
          have : 19 / 20 * (20 / 19 * (b0 : ℝ) * (3 / 2) ^ k) = b0 * (3 / 2) ^ k := by ring
          linarith
        · unfold pieceT
          rw [pow_succ] at hb2
          have hp : 0 < (b0 : ℝ) * (3 / 2) ^ k := by positivity
          nlinarith
      have : 0 ≤ ∑ i ∈ range k, bumpT (pieceT b0 i) b :=
        Finset.sum_nonneg (fun i _ => bumpT_nonneg _ _)
      linarith

theorem two_le_pieceT {b0 : ℕ} (hb0 : 2 ≤ b0) (i : ℕ) : 2 ≤ pieceT b0 i := by
  unfold pieceT
  have h1 : (2 : ℝ) ≤ b0 := by exact_mod_cast hb0
  have h2 : (1 : ℝ) ≤ (3 / 2) ^ i := one_le_pow₀ (by norm_num)
  nlinarith

/-- Facts on the Cauchy–Schwarz support. -/
theorem o_facts {a : ℤ} {d : ℕ} (hd : 1 ≤ d) {N Q Q' R S B₂ Cl x : ℝ} {𝒩 : Set (ℕ × ℕ)}
    (hx : 1 < x) (hN : 0 < N) (hQ : 1 / 2 ≤ Q) (hR : 0 < R) (hS : 0 < S)
    {o : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ}
    (ho : o ∈ (oBox a N Q Q' R S).filter (outerO a d N B₂ Cl x 𝒩)) :
    (0 < o.2.1 ∧ 0 < o.2.2.1 ∧ 0 < o.2.2.2.1 ∧ 0 < o.2.2.2.2.1 ∧
      0 < o.2.2.2.2.2 ∧ o.2.2.2.2.1 ≠ o.2.2.2.2.2 ∧
      ((d * o.1 : ℕ) : ℤ) ∣ (o.2.2.2.2.1 : ℤ) - o.2.2.2.2.2) ∧
    (fbc d o).1 ∈ hRange (N / Q) ∧
    ⌊N * R⌋₊ + 1 ≤ (fbc d o).2.1 ∧ ((fbc d o).2.1 : ℝ) ≤ 4 * (N * R) ∧
    ⌊N * R * S⌋₊ + 1 ≤ (fbc d o).2.2 ∧ ((fbc d o).2.2 : ℝ) ≤ 8 * (N * R * S) ∧
    (fbc d o).2.1.Coprime (fbc d o).2.2 := by
  obtain ⟨q, r₁, r₂, s₂, n₁, n₂⟩ := o
  obtain ⟨hob, hout⟩ := Finset.mem_filter.mp ho
  simp only [oBox, Finset.mem_product] at hob
  obtain ⟨hq, hr₁, hr₂, hs₂, hn₁, hn₂⟩ := hob
  unfold outerO outerCond at hout
  simp only at hout
  obtain ⟨c1, -, -, c4, c5, c6, -, c8⟩ := hout
  have hr₁' := (mem_dyadic hR.le).mp hr₁
  have hr₂' := (mem_dyadic hR.le).mp hr₂
  have hs₂' := (mem_dyadic hS.le).mp hs₂
  have hn₁' := (mem_dyadic hN.le).mp hn₁
  have hn₂' := (mem_dyadic hN.le).mp hn₂
  have hqQ : Q ≤ (q : ℝ) := by
    unfold qSet at hq
    exact (Nat.le_ceil Q).trans (by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1)
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := by linarith
    exact_mod_cast this
  have pos : ∀ {u : ℕ} {U : ℝ}, 0 < U → U < u → 0 < u := by
    intro u U hU hu
    have : (0 : ℝ) < u := by linarith
    exact_mod_cast this
  have hne : n₁ ≠ n₂ := by
    intro h
    rw [h, sub_self, abs_zero] at c8
    have : 0 < N / Real.log x ^ Cl :=
      div_pos hN (Real.rpow_pos_of_pos (Real.log_pos hx) _)
    linarith
  have hdvd : ((d * q : ℕ) : ℤ) ∣ (n₁ : ℤ) - n₂ := by
    have := (Nat.modEq_iff_dvd.mp c4)
    have e : ((q * d : ℕ) : ℤ) = ((d * q : ℕ) : ℤ) := by push_cast; ring
    rw [← e]
    have := dvd_neg.mpr this
    simpa using this
  refine ⟨⟨pos hR hr₁'.1, pos hR hr₂'.1, pos hS hs₂'.1, pos hN hn₁'.1, pos hN hn₂'.1, hne, hdvd⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold fbc fOf
    simp only
    obtain ⟨f, hf⟩ := hdvd
    rw [hf, Int.mul_ediv_cancel_left _ (by exact_mod_cast (Nat.mul_pos (by omega) hq0).ne')]
    have hf0 : f ≠ 0 := by
      rintro rfl
      have : (n₁ : ℤ) = n₂ := by linarith
      exact hne (by exact_mod_cast this)
    refine mem_hRange_of hf0 ?_
    have hfr : ((n₁ : ℝ) - n₂) = ((d * q : ℕ) : ℝ) * f := by exact_mod_cast hf
    have hlt : |(n₁ : ℝ) - n₂| < N := by rw [abs_lt]; constructor <;> linarith
    rw [hfr, abs_mul, abs_of_nonneg (by positivity)] at hlt
    have hdq : Q ≤ ((d * q : ℕ) : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    rw [le_div_iff₀ (by linarith)]
    nlinarith [abs_nonneg (f : ℝ)]
  · unfold fbc; simp only
    have : N * R < ((n₂ * r₁ : ℕ) : ℝ) := by
      push_cast; nlinarith [hn₂'.1, hr₁'.1]
    have := (Nat.floor_lt (by positivity)).mpr this
    omega
  · unfold fbc; simp only; push_cast; nlinarith [hn₂'.2, hr₁'.2]
  · unfold fbc; simp only
    have : N * R * S < ((n₁ * r₂ * s₂ : ℕ) : ℝ) := by
      push_cast
      have := mul_lt_mul'' hn₁'.1 hr₂'.1 hN.le hR.le
      have := mul_lt_mul'' this hs₂'.1 (by positivity) hS.le
      linarith
    have := (Nat.floor_lt (by positivity)).mpr this
    omega
  · unfold fbc; simp only; push_cast
    have := mul_le_mul hn₁'.2 hr₂'.2 (by positivity) (by positivity)
    have := mul_le_mul this hs₂'.2 (by positivity) (by positivity)
    linarith
  · unfold fbc; simp only
    have e := Nat.coprime_comm (m := r₁) (n := n₁)
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right] at c1 c5 c6 ⊢
    rw [e] at c5
    tauto

theorem bumpT_ne_zero_le {T : ℝ} (hT : 0 < T) {b : ℕ} (h : bumpT T b ≠ 0) :
    b ≤ ⌊2 * (4 / 5 * T)⌋₊ := by
  apply Nat.le_floor
  by_contra hc
  push Not at hc
  exact h (bumpT_eq_zero hT (Or.inr (by linarith)))

theorem W4_eq_box (l : ℕ → ℂ) (η : ℤ → ℂ) (a : ℤ) (S H F Tb Tc : ℝ) :
    W4 l η a S H F Tb Tc = ∑ t ∈ hRange F ×ˢ Icc 1 ⌊2 * (4 / 5 * Tb)⌋₊ ×ˢ Icc 1 ⌊2 * (4 / 5 * Tc)⌋₊,
      (if t.2.1.Coprime t.2.2 then gbc Tb Tc t.2.1 t.2.2 * ‖lemma51Ieta l η a t.1 t.2.1 t.2.2 S H‖ ^ 2
        else 0) := by
  unfold W4; rw [Finset.sum_product, Finset.sum_congr rfl (fun f _ => Finset.sum_product _ _ _)]

/-- One piece: `∑_{t ∈ U} g F ≤ W₄`, when `U` consists of coprime `(f,b,c)`, `f ∈ hRange F`. -/
theorem sum_piece_le_W4 (l : ℕ → ℂ) (η : ℤ → ℂ) (a : ℤ) (S H F : ℝ) {Tb Tc : ℝ} (hTb : 0 < Tb) (hTc : 0 < Tc)
    (U : Finset (ℤ × ℕ × ℕ))
    (hU : ∀ t ∈ U, t.1 ∈ hRange F ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧ t.2.1.Coprime t.2.2) :
    ∑ t ∈ U, gbc Tb Tc t.2.1 t.2.2 * ‖lemma51Ieta l η a t.1 t.2.1 t.2.2 S H‖ ^ 2 ≤
      W4 l η a S H F Tb Tc := by
  rw [W4_eq_box]
  set G : ℤ × ℕ × ℕ → ℝ := fun t =>
    if t.2.1.Coprime t.2.2 then gbc Tb Tc t.2.1 t.2.2 * ‖lemma51Ieta l η a t.1 t.2.1 t.2.2 S H‖ ^ 2
    else 0
  set G' : ℤ × ℕ × ℕ → ℝ := fun t => gbc Tb Tc t.2.1 t.2.2 * ‖lemma51Ieta l η a t.1 t.2.1 t.2.2 S H‖ ^ 2
  set V := U.filter (fun t => gbc Tb Tc t.2.1 t.2.2 ≠ 0)
  have e1 : ∑ t ∈ U, G' t = ∑ t ∈ V, G t := by
    rw [← Finset.sum_filter_of_ne (p := fun t => gbc Tb Tc t.2.1 t.2.2 ≠ 0)
      (fun t _ h hg => h (by simp only [G', hg, zero_mul]))]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    simp only [G]
    rw [if_pos (hU t (Finset.mem_filter.mp ht).1).2.2.2]
  change ∑ t ∈ U, G' t ≤ _
  rw [e1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
  · intro t ht
    obtain ⟨htU, hg⟩ := Finset.mem_filter.mp ht
    obtain ⟨h1, h2, h3, -⟩ := hU t htU
    unfold gbc at hg
    have hb : bumpT Tb t.2.1 ≠ 0 := fun h => hg (by rw [h, zero_mul])
    have hc : bumpT Tc t.2.2 ≠ 0 := fun h => hg (by rw [h, mul_zero])
    simp only [Finset.mem_product, Finset.mem_Icc]
    exact ⟨h1, ⟨h2, bumpT_ne_zero_le hTb hb⟩, ⟨h3, bumpT_ne_zero_le hTc hc⟩⟩
  · intro t _ _
    simp only [G]
    split_ifs
    · exact mul_nonneg (mul_nonneg (bumpT_nonneg _ _) (bumpT_nonneg _ _)) (by positivity)
    · exact le_rfl

/-- **Step D.** `∑_{o∈O} ‖I(o)‖² ≤ T³ ∑_{i<4,j<6} W₄(T_i, T'_j)`. -/
theorem sumO_le_W4 (l : ℕ → ℂ) (η : ℤ → ℂ) {a : ℤ} {d : ℕ} (hd : 1 ≤ d) {N Q Q' R S H B₂ Cl x L T : ℝ}
    {𝒩 : Set (ℕ × ℕ)} (hx : 1 < x) (hN : 1 ≤ N) (hQ : 1 / 2 ≤ Q) (hR : 1 / 2 ≤ R) (hNR : 1 ≤ N * R) (hS : 1 ≤ S)
    (hT0 : 0 ≤ T) (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hL : 8 * (N * R * S) ≤ L) :
    ∑ o ∈ (oBox a N Q Q' R S).filter (outerO a d N B₂ Cl x 𝒩),
      ‖lemma51Ieta l η a (fbc d o).1 (fbc d o).2.1 (fbc d o).2.2 S H‖ ^ 2 ≤
      T ^ 3 * ∑ i ∈ range 4, ∑ j ∈ range 6,
        W4 l η a S H (N / Q) (pieceT (⌊N * R⌋₊ + 1) i) (pieceT (⌊N * R * S⌋₊ + 1) j) := by
  set O := (oBox a N Q Q' R S).filter (outerO a d N B₂ Cl x 𝒩)
  set Fn : ℤ × ℕ × ℕ → ℝ := fun t => ‖lemma51Ieta l η a t.1 t.2.1 t.2.2 S H‖ ^ 2
  have hfacts := fun o (ho : o ∈ O) =>
    o_facts (Cl := Cl) hd hx (by linarith) hQ (by linarith) (by linarith) ho
  have h1 := sum_le_fiber d (by omega) O (fun o ho => (hfacts o ho).1) Fn (fun t => by positivity)
  change ∑ o ∈ O, Fn (fbc d o) ≤ _
  refine h1.trans ?_
  set b0 := ⌊N * R⌋₊ + 1
  set c0 := ⌊N * R * S⌋₊ + 1
  have hNRS : 1 ≤ N * R * S := by nlinarith
  have hb0 : 2 ≤ b0 := by have := Nat.le_floor (n := 1) (by simpa using hNR); omega
  have hc0 : 2 ≤ c0 := by have := Nat.le_floor (n := 1) (by simpa using hNRS); omega
  have hb0r : N * R < (b0 : ℝ) := by push_cast [b0]; exact Nat.lt_floor_add_one _
  have hc0r : N * R * S < (c0 : ℝ) := by push_cast [c0]; exact Nat.lt_floor_add_one _
  have hpt : ∀ t ∈ O.image (fbc d),
      (t.2.1.divisors.card : ℝ) * (t.2.2.divisors.card : ℝ) ^ 2 * Fn t ≤
      T ^ 3 * ∑ i ∈ range 4, ∑ j ∈ range 6,
        gbc (pieceT b0 i) (pieceT c0 j) t.2.1 t.2.2 * Fn t := by
    intro t ht
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨-, -, hb1, hb2, hc1, hc2, -⟩ := hfacts o ho
    have hbpos : 0 < (fbc d o).2.1 := by omega
    have hcpos : 0 < (fbc d o).2.2 := by omega
    have hτb := hT _ hbpos (by nlinarith)
    have hτc := hT _ hcpos (by linarith)
    have hF0 : 0 ≤ Fn (fbc d o) := by positivity
    have hcovb := cover_sum_ge_one (by omega : 1 ≤ b0) 4 hb1 (by nlinarith)
    have hcovc := cover_sum_ge_one (by omega : 1 ≤ c0) 6 hc1 (by nlinarith)
    have hsum : ∑ i ∈ range 4, ∑ j ∈ range 6,
        gbc (pieceT b0 i) (pieceT c0 j) (fbc d o).2.1 (fbc d o).2.2 * Fn (fbc d o) =
        (∑ i ∈ range 4, bumpT (pieceT b0 i) (fbc d o).2.1) *
          (∑ j ∈ range 6, bumpT (pieceT c0 j) (fbc d o).2.2) * Fn (fbc d o) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_mul]
      rfl
    rw [hsum]
    have hτ : (((fbc d o).2.1.divisors.card : ℝ) * ((fbc d o).2.2.divisors.card : ℝ) ^ 2) ≤
        T ^ 3 := by
      have h0 : (0 : ℝ) ≤ ((fbc d o).2.1.divisors.card : ℝ) := by positivity
      have h0' : (0 : ℝ) ≤ ((fbc d o).2.2.divisors.card : ℝ) := by positivity
      calc _ ≤ T * T ^ 2 := mul_le_mul hτb (pow_le_pow_left₀ h0' hτc 2) (by positivity) hT0
        _ = T ^ 3 := by ring
    have hcov : 1 ≤ (∑ i ∈ range 4, bumpT (pieceT b0 i) (fbc d o).2.1) *
          (∑ j ∈ range 6, bumpT (pieceT c0 j) (fbc d o).2.2) := by nlinarith
    calc _ ≤ T ^ 3 * Fn (fbc d o) := mul_le_mul_of_nonneg_right hτ hF0
      _ ≤ T ^ 3 * ((∑ i ∈ range 4, bumpT (pieceT b0 i) (fbc d o).2.1) *
          (∑ j ∈ range 6, bumpT (pieceT c0 j) (fbc d o).2.2) * Fn (fbc d o)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun j _ => ?_)
  refine sum_piece_le_W4 l η a S H (N / Q) (by have := two_le_pieceT hb0 i; linarith)
    (by have := two_le_pieceT hc0 j; linarith) _ (fun t ht => ?_)
  obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨-, hf, hb1, -, hc1, -, hcop⟩ := hfacts o ho
  exact ⟨hf, by omega, by omega, hcop⟩

end

end Goldbach1745928.V7.Lichtman
