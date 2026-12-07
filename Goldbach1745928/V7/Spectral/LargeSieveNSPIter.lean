import Goldbach1745928.V7.Spectral.LargeSieveSymComp
import Goldbach1745928.V7.Spectral.LargeSieveNSP

/-!
# Discrete non-stationary phase: the iterated symbols (spec1, leaf L4a)

`nspG F r k`: `G₀ = F`, `G_{k+1}(x) = G_k(x)/r(x) - G_k(x-1)/r(x-1)`.  If `F ∈ SymOn J`,
`1/r ∈ SymOn J` (both on `Ioo lo hi`, scale `D`), then `G_k ∈ SymOn (J-k)` on `Ioo (lo+k) hi`
with size `nspS S R D k` and scale `2^k D`.
-/

namespace Goldbach1745928.V7.Spectral.NSP

open Nat

theorem SymOn.restrict {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J : ℕ} {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V) (hVU : V ⊆ U) {S D : ℝ}
    {f : ℝ → F} (h : SymOn J U S D f) : SymOn J V S D f := by
  refine ⟨h.1.mono hVU, fun x hx j hj => ?_⟩
  rw [iteratedDerivWithin_of_isOpen_eq_iterate hV hx]
  have := h.2 x (hVU hx) j hj
  rwa [iteratedDerivWithin_of_isOpen_eq_iterate hU (hVU hx)] at this

theorem SymOn.of_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {J J' : ℕ} {U : Set ℝ} {S D : ℝ} {f : ℝ → F} (h : SymOn J U S D f) (hJ : J' ≤ J) :
    SymOn J' U S D f :=
  ⟨h.1.of_le (by exact_mod_cast hJ), fun x hx j hj => h.2 x hx j (hj.trans hJ)⟩

/-- The iterated Abel symbols. -/
noncomputable def nspG (F r : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => F
  | k + 1 => fun x => nspG F r k x * (r x)⁻¹ - nspG F r k (x - 1) * (r (x - 1))⁻¹

/-- Their sizes. -/
noncomputable def nspS (S R D : ℝ) : ℕ → ℝ
  | 0 => S
  | k + 1 => nspS S R D k * R * (2 ^ (k + 1) * D)

theorem nspG_sym {J : ℕ} {lo hi S R D : ℝ} (hD : 0 ≤ D) {F r : ℝ → ℂ}
    (hF : SymOn J (Set.Ioo lo hi) S D F) (hr : SymOn J (Set.Ioo lo hi) R D (fun x => (r x)⁻¹))
    {k : ℕ} (hk : k ≤ J) :
    SymOn (J - k) (Set.Ioo (lo + k) hi) (nspS S R D k) (2 ^ k * D) (nspG F r k) := by
  induction k with
  | zero => simpa [nspG, nspS] using hF
  | succ k ih =>
    have ih := ih (by omega)
    have hsub : Set.Ioo (lo + k) hi ⊆ Set.Ioo lo hi := fun x hx =>
      ⟨by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith [hx.1], hx.2⟩
    have hr' : SymOn (J - k) (Set.Ioo (lo + k) hi) R (2 ^ k * D) (fun x => (r x)⁻¹) :=
      ((hr.restrict isOpen_Ioo isOpen_Ioo hsub).of_le (Nat.sub_le J k)).mono hD le_rfl
        (le_mul_of_one_le_left hD (one_le_pow₀ (by norm_num)))
    have hH := ih.mul isOpen_Ioo hr'
    rw [show J - k = (J - (k + 1)) + 1 by omega] at hH
    have hd := hH.diff
    have e1 : lo + ((k + 1 : ℕ) : ℝ) = lo + k + 1 := by push_cast; ring
    have e2 : (2 : ℝ) ^ (k + 1) * D = 2 * (2 ^ k * D) := by ring
    rw [e1, e2]
    simpa [nspG, nspS, e2, mul_assoc] using hd

theorem nspS_nonneg {S R D : ℝ} (hS : 0 ≤ S) (hR : 0 ≤ R) (hD : 0 ≤ D) (k : ℕ) :
    0 ≤ nspS S R D k := by
  induction k with
  | zero => simpa [nspS]
  | succ k ih => simp only [nspS]; positivity

theorem nspS_le {S R D : ℝ} (hS : 0 ≤ S) (hR : 0 ≤ R) (hD : 0 ≤ D) {A k : ℕ} (hk : k ≤ A) :
    nspS S R D k ≤ S * (R * (2 ^ A * D)) ^ k := by
  induction k with
  | zero => simp [nspS]
  | succ k ih =>
    have ih := ih (by omega)
    simp only [nspS, pow_succ]
    have h2 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ A := pow_le_pow_right₀ (by norm_num) hk
    have h0 : 0 ≤ nspS S R D k := nspS_nonneg hS hR hD k
    calc nspS S R D k * R * (2 ^ (k + 1) * D) ≤ (S * (R * (2 ^ A * D)) ^ k) * R * (2 ^ A * D) := by
          gcongr
      _ = _ := by ring

theorem nspG_supp {F r : ℝ → ℂ} {a b : ℝ} (hF : ∀ x, x ∉ Set.Ioo a b → F x = 0) (k : ℕ) :
    ∀ x, x ∉ Set.Ioo a (b + k) → nspG F r k x = 0 := by
  induction k with
  | zero => simpa [nspG] using hF
  | succ k ih =>
    intro x hx
    simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
    push_cast at hx
    have h1 : x ∉ Set.Ioo a (b + k) := by
      simp only [Set.mem_Ioo, not_and_or, not_lt]; rcases hx with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    have h2 : x - 1 ∉ Set.Ioo a (b + k) := by
      simp only [Set.mem_Ioo, not_and_or, not_lt]; rcases hx with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    simp [nspG, ih x h1, ih (x - 1) h2]

/-- Phase `E(x) = e(Ψ x)` and the Abel denominator `r(x) = e(Ψ(x+1) - Ψ x) - 1`. -/
noncomputable def ePhase (Ψ : ℝ → ℝ) (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * Ψ x)

noncomputable def rDen (Ψ : ℝ → ℝ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (Ψ (x + 1) - Ψ x)) - 1

lemma ePhase_ratio (Ψ : ℝ → ℝ) (x : ℝ) : ePhase Ψ (x + 1) / ePhase Ψ x - 1 = rDen Ψ x := by
  simp only [ePhase, rDen, ← Complex.exp_sub]; congr 2; ring

theorem nsp_sum_eq {F : ℝ → ℂ} {Ψ : ℝ → ℝ} {a b : ℤ} {A : ℕ} (hab : a ≤ b)
    (hF : ∀ x, x ∉ Set.Ioo (a : ℝ) b → F x = 0)
    (hr0 : ∀ m : ℤ, (a : ℝ) < m → (m : ℝ) < b + A → rDen Ψ m ≠ 0) {k : ℕ} (hk : k ≤ A) :
    ∑ m ∈ Finset.Icc a (b + A), F m * ePhase Ψ m =
      (-1) ^ k * ∑ m ∈ Finset.Icc a (b + A), nspG F (rDen Ψ) k m * ePhase Ψ m := by
  induction k with
  | zero => simp [nspG]
  | succ k ih =>
    rw [ih (by omega)]
    have hab' : a ≤ b + A := by omega
    have hsupp := nspG_supp (r := rDen Ψ) hF k
    have key := abel_step (fun m : ℤ => nspG F (rDen Ψ) k m) (fun m : ℤ => ePhase Ψ m) a (b + A)
      hab' (fun m => Complex.exp_ne_zero _) (fun m hm => by
        rw [Ne, ← sub_eq_zero]
        have := ePhase_ratio Ψ m
        push_cast at this ⊢
        rw [this]
        refine hr0 m (by exact_mod_cast hm.1) ?_
        have := hm.2; exact_mod_cast this)
      (fun m hm => hsupp m (fun h => hm ⟨by exact_mod_cast h.1, by
        have h2 := h.2
        have : (m : ℝ) < ((b + A : ℤ) : ℝ) := by
          have := (Nat.cast_le (α := ℝ)).mpr (show k ≤ A by omega)
          push_cast; linarith
        exact_mod_cast this⟩))
    rw [key]
    have e : ∀ m : ℤ, (nspG F (rDen Ψ) k m / (ePhase Ψ ((m + 1 : ℤ) : ℝ) / ePhase Ψ m - 1) -
        nspG F (rDen Ψ) k ((m - 1 : ℤ) : ℝ) / (ePhase Ψ m / ePhase Ψ ((m - 1 : ℤ) : ℝ) - 1)) =
        nspG F (rDen Ψ) (k + 1) m := by
      intro m
      have h1 := ePhase_ratio Ψ m
      have h2 := ePhase_ratio Ψ ((m - 1 : ℤ) : ℝ)
      push_cast at h1 h2 ⊢
      rw [sub_add_cancel] at h2
      rw [h1, h2]; simp [nspG, div_eq_mul_inv]
    simp only [e]
    rw [pow_succ, mul_neg_one, neg_mul, mul_neg]

lemma norm_ePhase (Ψ : ℝ → ℝ) (x : ℝ) : ‖ePhase Ψ x‖ = 1 := by
  rw [ePhase, Complex.norm_exp]; simp

/-- **Discrete non-stationary phase bound** (A Abel steps). -/
theorem nsp_bound {J A : ℕ} (hA : A ≤ J) {lo hi S R D : ℝ} (hD : 0 ≤ D) (hS : 0 ≤ S)
    (hR : 0 ≤ R) {F : ℝ → ℂ} {Ψ : ℝ → ℝ} {a b : ℤ} (hab : a ≤ b) (hlo : lo + A ≤ a)
    (hhi : (b : ℝ) + A ≤ hi) (hF : SymOn J (Set.Ioo lo hi) S D F)
    (hFs : ∀ x, x ∉ Set.Ioo (a : ℝ) b → F x = 0)
    (hr : SymOn J (Set.Ioo lo hi) R D (fun x => (rDen Ψ x)⁻¹))
    (hr0 : ∀ x ∈ Set.Ioo lo hi, rDen Ψ x ≠ 0) :
    ‖∑ m ∈ Finset.Icc a (b + A), F m * ePhase Ψ m‖ ≤
      ((b : ℝ) + A - a + 1) * (S * (R * (2 ^ A * D)) ^ A) := by
  have hlo' : lo ≤ a := by have : (0 : ℝ) ≤ A := A.cast_nonneg; linarith
  rw [nsp_sum_eq hab hFs (fun m h1 h2 => hr0 m ⟨by linarith, by linarith⟩) le_rfl, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hG := nspG_sym hD hF hr hA
  have hsupp := nspG_supp (r := rDen Ψ) hFs A
  have hpt : ∀ m ∈ Finset.Icc a (b + A),
      ‖nspG F (rDen Ψ) A m * ePhase Ψ m‖ ≤ S * (R * (2 ^ A * D)) ^ A := by
    intro m _
    rw [norm_mul, norm_ePhase, mul_one]
    by_cases hm : (m : ℝ) ∈ Set.Ioo (a : ℝ) (b + A)
    · have hm' : (m : ℝ) ∈ Set.Ioo (lo + A) hi := ⟨by linarith [hm.1], by linarith [hm.2]⟩
      have := hG.2 m hm' 0 (Nat.zero_le _)
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one] at this
      exact this.trans (nspS_le hS hR hD le_rfl)
    · rw [hsupp m hm, norm_zero]; positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
  rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (le_of_eq ?_) (by positivity)
  have h0 : 0 ≤ b + A + 1 - a := by omega
  rw [show ((b + A + 1 - a).toNat : ℝ) = ((b + A + 1 - a : ℤ) : ℝ) by
    exact_mod_cast Int.toNat_of_nonneg h0]
  push_cast; ring

end Goldbach1745928.V7.Spectral.NSP
