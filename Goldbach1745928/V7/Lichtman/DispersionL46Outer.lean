import Goldbach1745928.V7.Lichtman.DispersionL46Weight
import Goldbach1745928.V7.Lichtman.Lemma51Outer

/-!
# Lemma 4.6, step 5: removing the weight from the general outer sum

For an admissible outer weight `w₀` and the weight `ψ̂₀(hκ_o/s)e(hκ_oβ_o/s)`,
`‖∑_o w₀(o) ∑_{s,(s,ac)=1} l₀(s) ∑_{1≤|h|≤H} W_o(s,h) e(ahf\overline{bs}/c)‖
   ≤ 2 · B · 3(12π²T² + 14πT + 1)`, `T = ⌊H⌋Γ/S`,
where `B` bounds every `lemma51Outer` (general Lemma 5.1). Proof: split `h = ±k`,
two-dimensional Abel summation in `(s, k)` (`abel2_bound`) with the majorant `3·mG`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

abbrev O6 := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

theorem sum_hRange_split (Y : ℝ) (g : ℤ → ℂ) :
    ∑ y ∈ hRange Y, g y = ∑ n ∈ Ioc 0 ⌊Y⌋₊, (g (1 * (n : ℤ)) + g (-1 * (n : ℤ))) := by
  have hsplit : hRange Y = (Ioc 0 ⌊Y⌋₊).image (fun n : ℕ => (n : ℤ)) ∪
      (Ioc 0 ⌊Y⌋₊).image (fun n : ℕ => -(n : ℤ)) := by
    ext y
    simp only [hRange, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image,
      Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases lt_or_gt_of_ne h3 with h | h
      · exact Or.inr ⟨y.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inl ⟨y.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint ((Ioc 0 ⌊Y⌋₊).image (fun n : ℕ => (n : ℤ)))
      ((Ioc 0 ⌊Y⌋₊).image (fun n : ℕ => -(n : ℤ))) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨m, hm, hm'⟩ := Finset.mem_image.mp h2
    have := (Finset.mem_Ioc.mp hn).1; have := (Finset.mem_Ioc.mp hm).1
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => by exact_mod_cast h),
    Finset.sum_image (fun x _ y _ h => by simpa using h), ← Finset.sum_add_distrib]
  simp

/-- The phase `e(ahf\overline{bs}/c)` of `lemma51Ieta` at `o`. -/
def phO (a : ℤ) (d : ℕ) (o : O6) (s : ℕ) (h : ℤ) : ℂ :=
  eC ((a : ℝ) * h * (fOf d o.1 o.2.2.2.2.1 o.2.2.2.2.2 : ℤ) *
      invMod (o.2.2.2.2.2 * o.2.1 * s) (o.2.2.2.2.1 * o.2.2.1 * o.2.2.2.1) /
    ((o.2.2.2.2.1 * o.2.2.1 * o.2.2.2.1 : ℕ) : ℝ))

/-- The `s`-coprimality of `lemma51Ieta` at `o`. -/
def copO (a : ℤ) (o : O6) (s : ℕ) : Prop :=
  s.Coprime (a.natAbs * (o.2.2.2.2.1 * o.2.2.1 * o.2.2.2.1))

theorem lemma51Outer_eq (w : O6 → ℂ) (l : ℕ → ℂ) (η : ℤ → ℂ) (a : ℤ) (d : ℕ)
    (N Q Q' R S H : ℝ) :
    lemma51Outer w l η a d N Q Q' R S H =
      ∑ o ∈ oBox a N Q Q' R S, w o * ∑ s ∈ dyadic S,
        ((if copO a o s then l s else 0) *
          ∑ n ∈ Ioc 0 ⌊H⌋₊, (η (1 * (n : ℤ)) * phO a d o s (1 * (n : ℤ)) +
            η (-1 * (n : ℤ)) * phO a d o s (-1 * (n : ℤ)))) := by
  unfold lemma51Outer lemma51Ieta
  refine Finset.sum_congr rfl (fun o _ => ?_)
  congr 1
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  unfold copO
  split_ifs
  · rw [sum_hRange_split]; rfl
  · simp

/-- `η_σ(h) = 1_{0 < σh ≤ k'}`. -/
def etaS (σ : ℤ) (k' : ℕ) (h : ℤ) : ℂ := if 0 < σ * h ∧ σ * h ≤ k' then 1 else 0

theorem norm_etaS_le (σ : ℤ) (k' : ℕ) (h : ℤ) : ‖etaS σ k' h‖ ≤ 1 := by
  unfold etaS; split_ifs <;> simp

theorem eta_sum (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) {k' Hm : ℕ} (hk : k' ≤ Hm) (F : ℤ → ℂ) :
    ∑ n ∈ Ioc 0 Hm, (etaS σ k' (1 * (n : ℤ)) * F (1 * (n : ℤ)) +
        etaS σ k' (-1 * (n : ℤ)) * F (-1 * (n : ℤ))) =
      ∑ n ∈ Ioc 0 k', F (σ * n) := by
  have hI : Ioc 0 k' = (Ioc 0 Hm).filter (fun n => n ≤ k') := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
  rw [hI, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have hn0 : 0 < n := (Finset.mem_Ioc.mp hn).1
  unfold etaS
  rcases hσ with rfl | rfl
  · by_cases h : n ≤ k'
    · simp [h, hn0]
    · simp [h]
  · by_cases h : n ≤ k'
    · simp [h, hn0]
    · simp [h]

/-- The `σ`-part with the weight. -/
def tSig (w₀ : O6 → ℂ) (l₀ : ℕ → ℂ) (a : ℤ) (d : ℕ) (σ : ℤ) (o : O6) (s k : ℕ) : ℂ :=
  w₀ o * (if copO a o s then l₀ s else 0) * phO a d o s (σ * k)

theorem partial_eq_outer (w₀ g : O6 → ℂ) (l₀ : ℕ → ℂ) (a : ℤ) (d : ℕ) (N Q Q' R S H : ℝ)
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) {s' k' : ℕ} (hs' : s' ≤ ⌊2 * S⌋₊) (hk' : k' ≤ ⌊H⌋₊) :
    ∑ o ∈ oBox a N Q Q' R S, g o *
        ∑ s ∈ Ioc ⌊S⌋₊ s', ∑ k ∈ Ioc 0 k', tSig w₀ l₀ a d σ o s k =
      lemma51Outer (fun o => g o * w₀ o) (fun s => if s ≤ s' then l₀ s else 0) (etaS σ k')
        a d N Q Q' R S H := by
  rw [lemma51Outer_eq]
  refine Finset.sum_congr rfl (fun o _ => ?_)
  rw [mul_assoc]
  congr 1
  have hI : Ioc ⌊S⌋₊ s' = (dyadic S).filter (fun s => s ≤ s') := by
    ext t; simp only [dyadic, Finset.mem_filter, Finset.mem_Ioc]; omega
  rw [hI, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [eta_sum σ hσ hk']
  unfold tSig
  split_ifs <;> simp [Finset.mul_sum, mul_assoc]

theorem card_dyadic_le_three {S : ℝ} (hS : 1 / 2 ≤ S) : (((dyadic S).card : ℕ) : ℝ) ≤ 3 * S := by
  unfold dyadic
  rw [Nat.card_Ioc]
  have h1 : (⌊2 * S⌋₊ : ℝ) ≤ 2 * S := Nat.floor_le (by linarith)
  have h2 : S < (⌊S⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one S
  have h3 : ⌊S⌋₊ ≤ ⌊2 * S⌋₊ := Nat.floor_le_floor (by linarith)
  rw [Nat.cast_sub h3]
  linarith

/-- **Removal of the Lemma 4.6 weight from the general outer sum.** -/
theorem outer_weight_bound {a : ℤ} {d : ℕ} {N Q Q' R S H B B₂ Cl x Γ : ℝ}
    {𝒩 : Set (ℕ × ℕ)} (hS : 1 / 2 ≤ S) (hΓ0 : 0 ≤ Γ)
    (hB : ∀ (w : O6 → ℂ) (l : ℕ → ℂ) (η : ℤ → ℂ),
      (∀ o, ‖w o‖ ≤ 1 / (((o.1 * o.2.1 * o.2.2.1 * o.2.2.2.1 : ℕ) : ℝ) * S)) →
      (∀ o, w o ≠ 0 → outerO a d N B₂ Cl x 𝒩 o) →
      (∀ s, ‖l s‖ ≤ 1) → (∀ h, ‖η h‖ ≤ 1) →
      ‖lemma51Outer w l η a d N Q Q' R S H‖ ≤ B)
    (w₀ : O6 → ℂ) (l₀ : ℕ → ℂ)
    (hw₀ : ∀ o, ‖w₀ o‖ ≤ 1 / (((o.1 * o.2.1 * o.2.2.1 * o.2.2.2.1 : ℕ) : ℝ) * S))
    (hw₀s : ∀ o, w₀ o ≠ 0 → outerO a d N B₂ Cl x 𝒩 o) (hl₀ : ∀ s, ‖l₀ s‖ ≤ 1)
    (κ β : O6 → ℝ)
    (hΓ : ∀ o ∈ oBox a N Q Q' R S, ∀ t ∈ Set.Icc (1 / 2 : ℝ) 3, |κ o * (β o - t)| ≤ Γ)
    (Wf : O6 → ℕ → ℤ → ℂ)
    (hW : ∀ (σ : ℤ), (σ = 1 ∨ σ = -1) → ∀ o ∈ oBox a N Q Q' R S, ∀ s ∈ dyadic S, ∀ (k : ℕ),
      Wf o s (σ * k) = wPhase ((σ : ℝ) * κ o) (β o) s k) :
    ‖∑ o ∈ oBox a N Q Q' R S, w₀ o * ∑ s ∈ dyadic S,
        ((if copO a o s then l₀ s else 0) * ∑ h ∈ hRange H, Wf o s h * phO a d o s h)‖ ≤
      2 * (B * (3 * (12 * π ^ 2 * (⌊H⌋₊ * Γ / S) ^ 2 + 14 * π * (⌊H⌋₊ * Γ / S) + 1))) := by
  set Hm := ⌊H⌋₊
  set s₀ := ⌊S⌋₊
  set s₁ := ⌊2 * S⌋₊
  have hS0 : 0 < S := by linarith
  have hB0 : 0 ≤ B := by
    have := hB (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun o => by simp; positivity)
      (fun o h => absurd rfl h) (fun _ => by simp) (fun _ => by simp)
    simpa [lemma51Outer] using this
  set Tσ := fun σ : ℤ => ∑ o ∈ oBox a N Q Q' R S, ∑ s ∈ Ioc s₀ s₁, ∑ k ∈ Ioc 0 Hm,
    tSig w₀ l₀ a d σ o s k * wPhase ((σ : ℝ) * κ o) (β o) s k
  have hsplit : ∑ o ∈ oBox a N Q Q' R S, w₀ o * ∑ s ∈ dyadic S,
      ((if copO a o s then l₀ s else 0) * ∑ h ∈ hRange H, Wf o s h * phO a d o s h) =
      Tσ 1 + Tσ (-1) := by
    simp only [Tσ, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun o ho => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [sum_hRange_split, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hW 1 (Or.inl rfl) o ho s hs, hW (-1) (Or.inr rfl) o ho s hs]
    unfold tSig
    push_cast
    ring
  have hsum := sum_mG_le hΓ0 hS0 (s₀ := s₀) (s₁ := s₁) (h₁ := Hm)
    (fun s hs => ((mem_dyadic hS0.le).mp hs).1) (card_dyadic_le_three hS)
  have one : ∀ σ : ℤ, (σ = 1 ∨ σ = -1) → ‖Tσ σ‖ ≤
      B * (3 * (12 * π ^ 2 * (Hm * Γ / S) ^ 2 + 14 * π * (Hm * Γ / S) + 1)) := by
    intro σ hσ
    have hab := abel2_bound (oBox a N Q Q' R S) s₀ s₁ Hm (tSig w₀ l₀ a d σ)
      (fun o s k => wPhase ((σ : ℝ) * κ o) (β o) s k) (fun s k => 3 * mG Γ s₁ Hm s k) B
      (fun s k => by have := mG_nonneg hΓ0 s₁ Hm s k; positivity)
      (by
        intro o ho s hs k hk
        rw [Finset.mem_Ioc] at hs hk
        refine d2_wPhase_le (fun t ht => ?_) (by omega) hs.2 hk.2
        have hσ' : |(σ : ℝ)| = 1 := by rcases hσ with rfl | rfl <;> simp
        rw [mul_assoc, abs_mul, hσ', one_mul]
        exact hΓ o ho t ht)
      (by
        intro g hg s' hs' k' hk'
        rw [Finset.mem_Ioc] at hs' hk'
        rw [partial_eq_outer w₀ g l₀ a d N Q Q' R S H σ hσ hs'.2 hk'.2]
        refine hB _ _ _ (fun o => ?_) (fun o ho => ?_) (fun s => ?_) (norm_etaS_le σ k')
        · rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hg o)).trans (hw₀ o)
        · exact hw₀s o (right_ne_zero_of_mul ho)
        · split_ifs
          · exact hl₀ s
          · simp)
    refine hab.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hB0
    have e3 : ∑ s ∈ Ioc s₀ s₁, ∑ h ∈ Ioc 0 Hm, 3 * mG Γ s₁ Hm s h =
        3 * ∑ s ∈ Ioc s₀ s₁, ∑ h ∈ Ioc 0 Hm, mG Γ s₁ Hm s h := by
      simp [Finset.mul_sum]
    rw [e3]
    linarith
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have h1 := one 1 (Or.inl rfl)
  have h2 := one (-1) (Or.inr rfl)
  linarith

end

end Goldbach1745928.V7.Lichtman
