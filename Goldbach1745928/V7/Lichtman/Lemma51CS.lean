import Goldbach1745928.V7.Lichtman.Lemma51Fourier

/-!
# Lemma 5.1, step 3: Cauchy–Schwarz (`W₂ → W₃`)

After the removal of `r₁s₁ ≤ B₁` (`lemma51W2_remove_B1`, with `B₁ = 4RS`) and the change of
variables `f dq = n₁ - n₂` (`cov_exp`), the `s₁`-conditions of `W₂` are exactly
`(s₁, |a| n₁r₂s₂) = 1`, and `W₂ = ∑_o w(o) I(o)` with `o = (q,r₁,r₂,s₂,n₁,n₂)`,
`|w(o)| ≤ 1/(R²S²Q)` and `I(o) = I(f, n₂r₁, n₁r₂s₂)` (`lemma51I`).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- Lichtman's inner sum `I(f,b,c) = ∑_{s₁∼S, (s₁,ac)=1} λ'_{s₁} ∑_{1≤|h|≤H'} e(ahf\overline{bs₁}/c)`. -/
def lemma51I (l : ℕ → ℂ) (a f : ℤ) (b c : ℕ) (S H' : ℝ) : ℂ :=
  ∑ s₁ ∈ (dyadic S).filter (fun s => s.Coprime (a.natAbs * c)),
    l s₁ * ∑ h ∈ hRange H', eC ((a : ℝ) * h * f * invMod (b * s₁) c / (c : ℕ))

/-- The conditions of `W₂` (with `B₁ = 4RS`) not involving `s₁`. -/
def outerCond (a : ℤ) (d : ℕ) (N B₂ Cl x : ℝ) (𝒩 : Set (ℕ × ℕ))
    (q r₁ r₂ s₂ n₁ n₂ : ℕ) : Prop :=
  r₁.Coprime (a.natAbs * r₂ * s₂) ∧ (r₂ * s₂).Coprime (a.natAbs * q * d * r₁) ∧
  ((r₂ * s₂ : ℕ) : ℝ) ≤ B₂ ∧ n₁ ≡ n₂ [MOD q * d] ∧ n₁.Coprime (n₂ * q * d * r₁) ∧
  n₂.Coprime (n₁ * q * d * r₂ * s₂) ∧ (n₁ * r₂ * s₂, n₂) ∈ 𝒩 ∧
  N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂|

theorem cond_split (a : ℤ) (d : ℕ) (N R S B₂ Cl x : ℝ) (𝒩 : Set (ℕ × ℕ))
    (q r₁ r₂ s₁ s₂ n₁ n₂ : ℕ) (hrs : ((r₁ * s₁ : ℕ) : ℝ) ≤ 4 * R * S) :
    (((r₁ * s₁).Coprime (a.natAbs * r₂ * s₂) ∧
        (r₂ * s₂).Coprime (a.natAbs * q * d * r₁ * s₁) ∧
        ((r₁ * s₁ : ℕ) : ℝ) ≤ 4 * R * S ∧ ((r₂ * s₂ : ℕ) : ℝ) ≤ B₂) ∧
      (n₁ ≡ n₂ [MOD q * d] ∧ n₁.Coprime (n₂ * q * d * r₁ * s₁) ∧
        n₂.Coprime (n₁ * q * d * r₂ * s₂) ∧ (n₁ * r₂ * s₂, n₂) ∈ 𝒩 ∧
        N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂|)) ↔
    (outerCond a d N B₂ Cl x 𝒩 q r₁ r₂ s₂ n₁ n₂ ∧ s₁.Coprime (a.natAbs * (n₁ * r₂ * s₂))) := by
  unfold outerCond
  have e1 := Nat.coprime_comm (m := r₂) (n := s₁)
  have e2 := Nat.coprime_comm (m := s₂) (n := s₁)
  have e3 := Nat.coprime_comm (m := n₁) (n := s₁)
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, e1, e2, e3]
  constructor
  · intro h; refine ⟨?_, ?_⟩ <;> tauto
  · intro h; refine ⟨⟨?_, ?_, hrs, ?_⟩, ?_⟩ <;> tauto

/-- The weight `w(o)` of `o = (q,r₁,r₂,s₂,n₁,n₂)` after Cauchy–Schwarz preparation. -/
def csWeight (α γ₁ γ₂ l₂ : ℕ → ℂ) (a : ℤ) (d : ℕ) (N S B₂ Cl x : ℝ) (𝒩 : Set (ℕ × ℕ))
    (q r₁ r₂ s₂ n₁ n₂ : ℕ) : ℂ :=
  if outerCond a d N B₂ Cl x 𝒩 q r₁ r₂ s₂ n₁ n₂ then
    γ₁ r₁ * γ₂ r₂ * l₂ s₂ * α n₁ * (starRingEnd ℂ) (α n₂) /
      (((r₁ * r₂ * s₂ * q : ℕ) : ℂ) * (S : ℂ))
  else 0

/-- `λ'_s = λ_s S/s` on `s ∼ S`. -/
def lPrime (l : ℕ → ℂ) (S : ℝ) (s : ℕ) : ℂ :=
  if s ∈ dyadic S then l s * ((S / s : ℝ) : ℂ) else 0

/-- `f = (n₁ - n₂)/(dq)`. -/
def fOf (d q n₁ n₂ : ℕ) : ℤ := ((n₁ : ℤ) - n₂) / ((d * q : ℕ) : ℤ)

theorem term_eq (α γ₁ l₁ γ₂ l₂ : ℕ → ℂ) (a : ℤ) (d : ℕ) (N R S H' B₂ Cl x : ℝ)
    (𝒩 : Set (ℕ × ℕ)) (hN : 0 ≤ N) (hR : 0 ≤ R) (hS : 0 < S)
    (q r₁ r₂ s₁ s₂ n₁ n₂ : ℕ) (hr₁ : r₁ ∈ dyadic R) (hr₂ : r₂ ∈ dyadic R)
    (hs₁ : s₁ ∈ dyadic S) (hs₂ : s₂ ∈ dyadic S) (hn₁ : n₁ ∈ dyadic N) (hq : 0 < q) :
    (if (r₁ * s₁).Coprime (a.natAbs * r₂ * s₂) ∧
        (r₂ * s₂).Coprime (a.natAbs * q * d * r₁ * s₁) ∧
        ((r₁ * s₁ : ℕ) : ℝ) ≤ 4 * R * S ∧ ((r₂ * s₂ : ℕ) : ℝ) ≤ B₂ then
      γ₁ r₁ * l₁ s₁ * γ₂ r₂ * l₂ s₂ / ((r₁ * r₂ * s₁ * s₂ * q : ℕ) : ℂ) *
        (if n₁ ≡ n₂ [MOD q * d] ∧ n₁.Coprime (n₂ * q * d * r₁ * s₁) ∧
            n₂.Coprime (n₁ * q * d * r₂ * s₂) ∧ (n₁ * r₂ * s₂, n₂) ∈ 𝒩 ∧
            N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂| then
          α n₁ * (starRingEnd ℂ) (α n₂) *
            ∑ h ∈ hRange H',
              eC ((a : ℝ) * h * ((n₁ : ℝ) - n₂) * invMod (n₂ * r₁ * s₁ * d * q) (n₁ * r₂ * s₂) /
                (n₁ * r₂ * s₂ : ℕ))
        else 0)
    else 0) =
    csWeight α γ₁ γ₂ l₂ a d N S B₂ Cl x 𝒩 q r₁ r₂ s₂ n₁ n₂ *
      (if s₁.Coprime (a.natAbs * (n₁ * r₂ * s₂)) then
        lPrime l₁ S s₁ * ∑ h ∈ hRange H',
          eC ((a : ℝ) * h * fOf d q n₁ n₂ * invMod (n₂ * r₁ * s₁) (n₁ * r₂ * s₂) /
            (n₁ * r₂ * s₂ : ℕ))
      else 0) := by
  have hpos : ∀ {T : ℝ} {n : ℕ}, 0 ≤ T → n ∈ dyadic T → 0 < n := by
    intro T n hT hn
    have := ((mem_dyadic hT).mp hn).1
    exact_mod_cast (lt_of_le_of_lt hT this)
  have pr₁ := hpos hR hr₁; have pr₂ := hpos hR hr₂
  have ps₁ := hpos hS.le hs₁; have ps₂ := hpos hS.le hs₂; have pn₁ := hpos hN hn₁
  have hrs : ((r₁ * s₁ : ℕ) : ℝ) ≤ 4 * R * S := by
    have h1 := ((mem_dyadic hR).mp hr₁).2; have h2 := ((mem_dyadic hS.le).mp hs₁).2
    push_cast
    nlinarith [mul_le_mul h1 h2 (Nat.cast_nonneg _) (by linarith)]
  have hsplit := cond_split a d N R S B₂ Cl x 𝒩 q r₁ r₂ s₁ s₂ n₁ n₂ hrs
  by_cases hall : (((r₁ * s₁).Coprime (a.natAbs * r₂ * s₂) ∧
        (r₂ * s₂).Coprime (a.natAbs * q * d * r₁ * s₁) ∧
        ((r₁ * s₁ : ℕ) : ℝ) ≤ 4 * R * S ∧ ((r₂ * s₂ : ℕ) : ℝ) ≤ B₂) ∧
      (n₁ ≡ n₂ [MOD q * d] ∧ n₁.Coprime (n₂ * q * d * r₁ * s₁) ∧
        n₂.Coprime (n₁ * q * d * r₂ * s₂) ∧ (n₁ * r₂ * s₂, n₂) ∈ 𝒩 ∧
        N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂|))
  · obtain ⟨hout, hs1c⟩ := hsplit.mp hall
    rw [if_pos hall.1, if_pos hall.2, if_pos hs1c]
    unfold csWeight lPrime
    rw [if_pos hout, if_pos hs₁]
    have hcop : (n₂ * r₁ * s₁ * d * q).Coprime (n₁ * r₂ * s₂) := by
      obtain ⟨⟨c1, c2, -, -⟩, -, c4, c5, -⟩ := hall
      simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right] at c1 c2 c4 c5 ⊢
      and_intros
      all_goals first | tauto | (apply Nat.Coprime.symm; tauto)
    have hf : (n₁ : ℤ) - n₂ = fOf d q n₁ n₂ * (d * q) := by
      have hd : ((q * d : ℕ) : ℤ) ∣ (n₂ : ℤ) - n₁ := hall.2.1.dvd
      have hd' : ((d * q : ℕ) : ℤ) ∣ (n₁ : ℤ) - n₂ := by
        rw [mul_comm d q, ← dvd_neg, neg_sub]; exact hd
      unfold fOf
      have := Int.ediv_mul_cancel hd'
      push_cast at this ⊢
      exact this.symm
    have hm : 0 < n₁ * r₂ * s₂ := by positivity
    rw [Finset.sum_congr rfl
      (fun h _ => cov_exp a h (fOf d q n₁ n₂) n₁ n₂ r₁ s₁ r₂ s₂ d q hm hcop hf)]
    generalize (∑ h ∈ hRange H', eC ((a : ℝ) * h * fOf d q n₁ n₂ *
      invMod (n₂ * r₁ * s₁) (n₁ * r₂ * s₂) / (n₁ * r₂ * s₂ : ℕ))) = E
    have hs0 : (s₁ : ℂ) ≠ 0 := by exact_mod_cast ps₁.ne'
    have hS0 : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
    have hr10 : (r₁ : ℂ) ≠ 0 := by exact_mod_cast pr₁.ne'
    have hr20 : (r₂ : ℂ) ≠ 0 := by exact_mod_cast pr₂.ne'
    have hs20 : (s₂ : ℂ) ≠ 0 := by exact_mod_cast ps₂.ne'
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    clear hsplit hall hout hcop hf hs1c
    simp only [Nat.cast_mul, Complex.ofReal_div, Complex.ofReal_natCast]
    field_simp
  · rw [hsplit] at hall
    have lhs0 : (if (r₁ * s₁).Coprime (a.natAbs * r₂ * s₂) ∧
        (r₂ * s₂).Coprime (a.natAbs * q * d * r₁ * s₁) ∧
        ((r₁ * s₁ : ℕ) : ℝ) ≤ 4 * R * S ∧ ((r₂ * s₂ : ℕ) : ℝ) ≤ B₂ then
      γ₁ r₁ * l₁ s₁ * γ₂ r₂ * l₂ s₂ / ((r₁ * r₂ * s₁ * s₂ * q : ℕ) : ℂ) *
        (if n₁ ≡ n₂ [MOD q * d] ∧ n₁.Coprime (n₂ * q * d * r₁ * s₁) ∧
            n₂.Coprime (n₁ * q * d * r₂ * s₂) ∧ (n₁ * r₂ * s₂, n₂) ∈ 𝒩 ∧
            N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂| then
          α n₁ * (starRingEnd ℂ) (α n₂) *
            ∑ h ∈ hRange H',
              eC ((a : ℝ) * h * ((n₁ : ℝ) - n₂) * invMod (n₂ * r₁ * s₁ * d * q) (n₁ * r₂ * s₂) /
                (n₁ * r₂ * s₂ : ℕ))
        else 0)
    else 0) = 0 := by
      split_ifs with h1 h2
      · exact absurd (hsplit.mp ⟨h1, h2⟩) hall
      · rw [mul_zero]
      · rfl
    rw [lhs0]
    unfold csWeight
    by_cases ho : outerCond a d N B₂ Cl x 𝒩 q r₁ r₂ s₂ n₁ n₂
    · rw [if_pos ho, if_neg (fun h => hall ⟨ho, h⟩), mul_zero]
    · rw [if_neg ho, zero_mul]

/-- The `q`-range of `W`. -/
def qSet (a : ℤ) (Q Q' : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈Q⌉₊ ⌊Q'⌋₊).filter (fun q => q.Coprime a.natAbs)

/-- The box of `o = (q,r₁,r₂,s₂,n₁,n₂)`. -/
def oBox (a : ℤ) (N Q Q' R S : ℝ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  qSet a Q Q' ×ˢ dyadic R ×ˢ dyadic R ×ˢ dyadic S ×ˢ dyadic N ×ˢ dyadic N

/-- `I(o) = I(f, n₂r₁, n₁r₂s₂)`. -/
def Iof (l : ℕ → ℂ) (a : ℤ) (d : ℕ) (S H' : ℝ) (o : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℂ :=
  lemma51I l a (fOf d o.1 o.2.2.2.2.1 o.2.2.2.2.2) (o.2.2.2.2.2 * o.2.1)
    (o.2.2.2.2.1 * o.2.2.1 * o.2.2.2.1) S H'

def wOf (α γ₁ γ₂ l₂ : ℕ → ℂ) (a : ℤ) (d : ℕ) (N S B₂ Cl x : ℝ) (𝒩 : Set (ℕ × ℕ))
    (o : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℂ :=
  csWeight α γ₁ γ₂ l₂ a d N S B₂ Cl x 𝒩 o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2

theorem ite_mul_sum_sum {ι κ : Type*} (P : Prop) [Decidable P] (c : ℂ) (s : Finset ι)
    (t : Finset κ) (g : ι → κ → ℂ) :
    (if P then c * ∑ i ∈ s, ∑ j ∈ t, g i j else 0) =
      ∑ i ∈ s, ∑ j ∈ t, if P then c * g i j else 0 := by
  split_ifs <;> simp [Finset.mul_sum]

/-- **Step 3a.** `W₂` (with `B₁ = 4RS`) as `∑_o w(o) I(o)`. -/
theorem W2_eq_sum (α γ₁ l₁ γ₂ l₂ : ℕ → ℂ) (a : ℤ) (d : ℕ) (N Q Q' R S H' B₂ Cl x : ℝ)
    (𝒩 : Set (ℕ × ℕ)) (hN : 0 ≤ N) (hQ : 0 < Q) (hR : 0 ≤ R) (hS : 0 < S) :
    lemma51W2 α γ₁ l₁ γ₂ l₂ a d N Q Q' R S H' (4 * R * S) B₂ Cl x 𝒩 =
      ∑ o ∈ oBox a N Q Q' R S,
        wOf α γ₁ γ₂ l₂ a d N S B₂ Cl x 𝒩 o * Iof (lPrime l₁ S) a d S H' o := by
  unfold lemma51W2 oBox
  simp only [Finset.sum_product, wOf, Iof, lemma51I, lemma51Inner]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  have hq0 : 0 < q := by
    have h1 : 1 ≤ ⌈Q⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    omega
  refine Finset.sum_congr rfl (fun r₁ hr₁ => ?_)
  refine Finset.sum_congr rfl (fun r₂ hr₂ => ?_)
  simp only [ite_mul_sum_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s₂ hs₂ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n₁ hn₁ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun n₂ _ => ?_)
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s₁ hs₁ => ?_)
  exact term_eq α γ₁ l₁ γ₂ l₂ a d N R S H' B₂ Cl x 𝒩 hN hR hS q r₁ r₂ s₁ s₂ n₁ n₂
    hr₁ hr₂ hs₁ hs₂ hn₁ hq0

def outerO (a : ℤ) (d : ℕ) (N B₂ Cl x : ℝ) (𝒩 : Set (ℕ × ℕ)) (o : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    Prop :=
  outerCond a d N B₂ Cl x 𝒩 o.1 o.2.1 o.2.2.1 o.2.2.2.1 o.2.2.2.2.1 o.2.2.2.2.2

theorem wOf_norm_le (α γ₁ γ₂ l₂ : ℕ → ℂ) (a : ℤ) (d : ℕ) (N Q Q' R S B₂ Cl x : ℝ)
    (𝒩 : Set (ℕ × ℕ)) (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    (hα : ∀ n, ‖α n‖ ≤ 1) (hγ₁ : ∀ n, ‖γ₁ n‖ ≤ 1) (hγ₂ : ∀ n, ‖γ₂ n‖ ≤ 1)
    (hl₂ : ∀ n, ‖l₂ n‖ ≤ 1) (o : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (ho : o ∈ oBox a N Q Q' R S) :
    ‖wOf α γ₁ γ₂ l₂ a d N S B₂ Cl x 𝒩 o‖ ≤
      if outerO a d N B₂ Cl x 𝒩 o then 1 / (R ^ 2 * S ^ 2 * Q) else 0 := by
  obtain ⟨q, r₁, r₂, s₂, n₁, n₂⟩ := o
  simp only [oBox, Finset.mem_product] at ho
  obtain ⟨hq, hr₁, hr₂, hs₂, -, -⟩ := ho
  unfold wOf csWeight outerO
  simp only
  split_ifs with h
  · have hq' : Q ≤ (q : ℝ) := by
      unfold qSet at hq
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      exact (Nat.le_ceil Q).trans (by exact_mod_cast this)
    have hr₁' := ((mem_dyadic hR.le).mp hr₁).1
    have hr₂' := ((mem_dyadic hR.le).mp hr₂).1
    have hs₂' := ((mem_dyadic hS.le).mp hs₂).1
    have hdn : ‖((r₁ * r₂ * s₂ * q : ℕ) : ℂ) * (S : ℂ)‖ = ((r₁ * r₂ * s₂ * q : ℕ) : ℝ) * S := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hS.le]
    rw [norm_div, hdn]
    have hnum : ‖γ₁ r₁ * γ₂ r₂ * l₂ s₂ * α n₁ * (starRingEnd ℂ) (α n₂)‖ ≤ 1 := by
      simp only [norm_mul, Complex.norm_conj]
      have := hγ₁ r₁; have := hγ₂ r₂; have := hl₂ s₂; have := hα n₁; have := hα n₂
      have h0 := norm_nonneg (γ₁ r₁); have := norm_nonneg (γ₂ r₂)
      have := norm_nonneg (l₂ s₂); have := norm_nonneg (α n₁); have := norm_nonneg (α n₂)
      calc _ ≤ (1 : ℝ) * 1 * 1 * 1 * 1 := by gcongr
        _ = 1 := by norm_num
    have hden : R ^ 2 * S ^ 2 * Q ≤ ((r₁ * r₂ * s₂ * q : ℕ) : ℝ) * S := by
      push_cast
      have := mul_le_mul hr₁'.le hr₂'.le hR.le (by linarith)
      have := mul_le_mul this hs₂'.le hS.le (by positivity)
      have := mul_le_mul this hq' hQ.le (by positivity)
      nlinarith
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hden) (by positivity)]
    have := mul_le_mul_of_nonneg_right hnum (le_of_lt (by positivity : (0:ℝ) < R ^ 2 * S ^ 2 * Q))
    linarith
  · simp

/-- **Step 3 (Cauchy–Schwarz).** `‖W₂‖² ≤ #O · ∑_{o∈O} ‖I(o)‖² / (R²S²Q)²`, `O` the support
of the outer conditions. -/
theorem W2_cauchy (α γ₁ l₁ γ₂ l₂ : ℕ → ℂ) (a : ℤ) (d : ℕ) (N Q Q' R S H' B₂ Cl x : ℝ)
    (𝒩 : Set (ℕ × ℕ)) (hN : 0 ≤ N) (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    (hα : ∀ n, ‖α n‖ ≤ 1) (hγ₁ : ∀ n, ‖γ₁ n‖ ≤ 1) (hγ₂ : ∀ n, ‖γ₂ n‖ ≤ 1)
    (hl₂ : ∀ n, ‖l₂ n‖ ≤ 1) :
    ‖lemma51W2 α γ₁ l₁ γ₂ l₂ a d N Q Q' R S H' (4 * R * S) B₂ Cl x 𝒩‖ ^ 2 ≤
      ((oBox a N Q Q' R S).filter (outerO a d N B₂ Cl x 𝒩)).card *
        (∑ o ∈ (oBox a N Q Q' R S).filter (outerO a d N B₂ Cl x 𝒩),
          ‖Iof (lPrime l₁ S) a d S H' o‖ ^ 2) / (R ^ 2 * S ^ 2 * Q) ^ 2 := by
  rw [W2_eq_sum α γ₁ l₁ γ₂ l₂ a d N Q Q' R S H' B₂ Cl x 𝒩 hN hQ hR.le hS]
  set O := (oBox a N Q Q' R S).filter (outerO a d N B₂ Cl x 𝒩)
  have h1 : ‖∑ o ∈ oBox a N Q Q' R S,
      wOf α γ₁ γ₂ l₂ a d N S B₂ Cl x 𝒩 o * Iof (lPrime l₁ S) a d S H' o‖ ≤
      (∑ o ∈ O, ‖Iof (lPrime l₁ S) a d S H' o‖) / (R ^ 2 * S ^ 2 * Q) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div, Finset.sum_filter]
    refine Finset.sum_le_sum (fun o ho => ?_)
    rw [norm_mul]
    have hw := wOf_norm_le α γ₁ γ₂ l₂ a d N Q Q' R S B₂ Cl x 𝒩 hQ hR hS hα hγ₁ hγ₂ hl₂ o ho
    split_ifs at hw ⊢ with h
    · calc _ ≤ 1 / (R ^ 2 * S ^ 2 * Q) * ‖Iof (lPrime l₁ S) a d S H' o‖ :=
            mul_le_mul_of_nonneg_right hw (norm_nonneg _)
        _ = _ := by ring
    · have : ‖wOf α γ₁ γ₂ l₂ a d N S B₂ Cl x 𝒩 o‖ = 0 := le_antisymm hw (norm_nonneg _)
      rw [this, zero_mul]
  have h2 := sq_sum_le_card_mul_sum_sq (s := O) (f := fun o => ‖Iof (lPrime l₁ S) a d S H' o‖)
  have hD : 0 < R ^ 2 * S ^ 2 * Q := by positivity
  calc _ ≤ ((∑ o ∈ O, ‖Iof (lPrime l₁ S) a d S H' o‖) / (R ^ 2 * S ^ 2 * Q)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = (∑ o ∈ O, ‖Iof (lPrime l₁ S) a d S H' o‖) ^ 2 / (R ^ 2 * S ^ 2 * Q) ^ 2 := by
        rw [div_pow]
    _ ≤ _ := by
        gcongr

end

end Goldbach1745928.V7.Lichtman
