import Goldbach1745928.V7.Lichtman.Dispersion

/-!
# Complex coefficients reduce to real coefficients in Prop 5.2

`prop52A_of_real_proved : Prop52AReal → LichtmanProp52A`: `prop52Sum` is additive in each of
its five coefficient sequences, so splitting each sequence into real and imaginary parts
bounds the complex sum by `32` real sums.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

/-- Real part sequence. -/
def reS (u : ℕ → ℂ) : ℕ → ℝ := fun n => (u n).re

/-- Imaginary part sequence. -/
def imS (u : ℕ → ℂ) : ℕ → ℝ := fun n => (u n).im

theorem split_seq (u : ℕ → ℂ) :
    u = fun n => ((reS u n : ℝ) : ℂ) + Complex.I * ((imS u n : ℝ) : ℂ) := by
  funext n; simp only [reS, imS]; rw [mul_comm]; exact (Complex.re_add_im _).symm

theorem abs_reS_le {u : ℕ → ℂ} (h : ∀ n, ‖u n‖ ≤ 1) (n : ℕ) : |reS u n| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (h n)

theorem abs_imS_le {u : ℕ → ℂ} (h : ∀ n, ‖u n‖ ≤ 1) (n : ℕ) : |imS u n| ≤ 1 :=
  (Complex.abs_im_le_norm _).trans (h n)

theorem reS_ne {u : ℕ → ℂ} {n : ℕ} (h : reS u n ≠ 0) : u n ≠ 0 := by
  intro h0; apply h; simp [reS, h0]

theorem imS_ne {u : ℕ → ℂ} {n : ℕ} (h : imS u n ≠ 0) : u n ≠ 0 := by
  intro h0; apply h; simp [imS, h0]

/-- The Siegel–Walfisz discrepancy is real-linear. -/
theorem sw_expr_re (α : ℕ → ℂ) (s t : Finset ℕ) (φ : ℝ) :
    ((∑ n ∈ s, ((reS α n : ℝ) : ℂ)) - (1 / (φ : ℂ)) * ∑ n ∈ t, ((reS α n : ℝ) : ℂ)) =
      (((∑ n ∈ s, α n) - (1 / (φ : ℂ)) * ∑ n ∈ t, α n).re : ℂ) := by
  have : (1 / (φ : ℂ)) = ((1 / φ : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  simp only [Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum, reS]
  push_cast; rfl

theorem sw_expr_im (α : ℕ → ℂ) (s t : Finset ℕ) (φ : ℝ) :
    ((∑ n ∈ s, ((imS α n : ℝ) : ℂ)) - (1 / (φ : ℂ)) * ∑ n ∈ t, ((imS α n : ℝ) : ℂ)) =
      (((∑ n ∈ s, α n) - (1 / (φ : ℂ)) * ∑ n ∈ t, α n).im : ℂ) := by
  have : (1 / (φ : ℂ)) = ((1 / φ : ℝ) : ℂ) := by push_cast; rfl
  rw [this]
  simp only [Complex.sub_im, Complex.im_ofReal_mul, Complex.im_sum, imS]
  push_cast; rfl

theorem sw_reS {α : ℕ → ℂ} {N : ℝ} {B : ℕ} {K : ℝ → ℝ} (h : SiegelWalfiszAt α N B K) :
    SiegelWalfiszAt (fun n => ((reS α n : ℝ) : ℂ)) N B K := by
  intro A hA d q c hd hq hc
  have := h A hA d q c hd hq hc
  have e := sw_expr_re α (dyadic N |>.filter (fun n => n ≡ c [MOD q] ∧ n.Coprime d))
    (dyadic N |>.filter (fun n => n.Coprime (d * q))) (q.totient : ℝ)
  simp only [Complex.ofReal_natCast] at e
  simp only [Finset.sum_filter] at e this ⊢
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans this

theorem sw_imS {α : ℕ → ℂ} {N : ℝ} {B : ℕ} {K : ℝ → ℝ} (h : SiegelWalfiszAt α N B K) :
    SiegelWalfiszAt (fun n => ((imS α n : ℝ) : ℂ)) N B K := by
  intro A hA d q c hd hq hc
  have := h A hA d q c hd hq hc
  have e := sw_expr_im α (dyadic N |>.filter (fun n => n ≡ c [MOD q] ∧ n.Coprime d))
    (dyadic N |>.filter (fun n => n.Coprime (d * q))) (q.totient : ℝ)
  simp only [Complex.ofReal_natCast] at e
  simp only [Finset.sum_filter] at e this ⊢
  rw [e, Complex.norm_real, Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans this

/-! ### Linearity of `prop52Sum` in each slot -/

section lin
variable (N M Q₁ Q₂ Q₃ : ℝ) (a : ℤ)

theorem delta_lin_left (p r β : ℕ → ℂ) (c : ℂ) :
    lichtmanDelta (fun n => p n + c * r n) β N M a =
      fun q => lichtmanDelta p β N M a q + c * lichtmanDelta r β N M a q := by
  funext q; simp only [lichtmanDelta, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro _ _; apply sum_congr rfl; intro _ _; ring

theorem delta_lin_right (α p r : ℕ → ℂ) (c : ℂ) :
    lichtmanDelta α (fun n => p n + c * r n) N M a =
      fun q => lichtmanDelta α p N M a q + c * lichtmanDelta α r N M a q := by
  funext q; simp only [lichtmanDelta, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro _ _; apply sum_congr rfl; intro _ _; ring

theorem lin1 (p r β γ l ν : ℕ → ℂ) (c : ℂ) :
    prop52Sum (fun n => p n + c * r n) β γ l ν N M Q₁ Q₂ Q₃ a =
      prop52Sum p β γ l ν N M Q₁ Q₂ Q₃ a + c * prop52Sum r β γ l ν N M Q₁ Q₂ Q₃ a := by
  simp only [prop52Sum, delta_lin_left, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro _ _; apply sum_congr rfl; intro _ _
  apply sum_congr rfl; intro _ _; ring

theorem lin2 (α p r γ l ν : ℕ → ℂ) (c : ℂ) :
    prop52Sum α (fun n => p n + c * r n) γ l ν N M Q₁ Q₂ Q₃ a =
      prop52Sum α p γ l ν N M Q₁ Q₂ Q₃ a + c * prop52Sum α r γ l ν N M Q₁ Q₂ Q₃ a := by
  simp only [prop52Sum, delta_lin_right, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro _ _; apply sum_congr rfl; intro _ _
  apply sum_congr rfl; intro _ _; ring

theorem lin3 (α β p r l ν : ℕ → ℂ) (c : ℂ) :
    prop52Sum α β (fun n => p n + c * r n) l ν N M Q₁ Q₂ Q₃ a =
      prop52Sum α β p l ν N M Q₁ Q₂ Q₃ a + c * prop52Sum α β r l ν N M Q₁ Q₂ Q₃ a := by
  simp only [prop52Sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro _ _; apply sum_congr rfl; intro _ _
  apply sum_congr rfl; intro _ _; ring

theorem lin4 (α β γ p r ν : ℕ → ℂ) (c : ℂ) :
    prop52Sum α β γ (fun n => p n + c * r n) ν N M Q₁ Q₂ Q₃ a =
      prop52Sum α β γ p ν N M Q₁ Q₂ Q₃ a + c * prop52Sum α β γ r ν N M Q₁ Q₂ Q₃ a := by
  simp only [prop52Sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro _ _; apply sum_congr rfl; intro _ _
  apply sum_congr rfl; intro _ _; ring

theorem lin5 (α β γ l p r : ℕ → ℂ) (c : ℂ) :
    prop52Sum α β γ l (fun n => p n + c * r n) N M Q₁ Q₂ Q₃ a =
      prop52Sum α β γ l p N M Q₁ Q₂ Q₃ a + c * prop52Sum α β γ l r N M Q₁ Q₂ Q₃ a := by
  simp only [prop52Sum, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro _ _; apply sum_congr rfl; intro _ _
  apply sum_congr rfl; intro _ _; ring

end lin

theorem norm_add_I_mul_le {X Y : ℂ} {B : ℝ} (hX : ‖X‖ ≤ B) (hY : ‖Y‖ ≤ B) :
    ‖X + Complex.I * Y‖ ≤ 2 * B := by
  calc ‖X + Complex.I * Y‖ ≤ ‖X‖ + ‖Complex.I * Y‖ := norm_add_le _ _
    _ = ‖X‖ + ‖Y‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ 2 * B := by linarith

/-- Coefficient constraints on one sequence (bounded by one, support predicate `P`). -/
def Adm (P : ℕ → Prop) (u : ℕ → ℂ) : Prop := (∀ n, ‖u n‖ ≤ 1) ∧ ∀ n, u n ≠ 0 → P n

/-- `u` takes real values. -/
def RealSeq (u : ℕ → ℂ) : Prop := ∃ v : ℕ → ℝ, u = fun n => (v n : ℂ)

theorem adm_reS {P : ℕ → Prop} {u : ℕ → ℂ} (h : Adm P u) :
    Adm P (fun n => ((reS u n : ℝ) : ℂ)) ∧ RealSeq (fun n => ((reS u n : ℝ) : ℂ)) :=
  ⟨⟨fun n => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_reS_le h.1 n,
    fun n hn => h.2 n (reS_ne (fun h0 => hn (by simp only [h0, Complex.ofReal_zero])))⟩, ⟨_, rfl⟩⟩

theorem adm_imS {P : ℕ → Prop} {u : ℕ → ℂ} (h : Adm P u) :
    Adm P (fun n => ((imS u n : ℝ) : ℂ)) ∧ RealSeq (fun n => ((imS u n : ℝ) : ℂ)) :=
  ⟨⟨fun n => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_imS_le h.1 n,
    fun n hn => h.2 n (imS_ne (fun h0 => hn (by simp only [h0, Complex.ofReal_zero])))⟩, ⟨_, rfl⟩⟩

/-- **Complex → real reduction** for `LichtmanProp52A`. -/
theorem prop52A_of_real_proved (h : Prop52AReal) : LichtmanProp52A := by
  obtain ⟨ε₀, hε₀, H⟩ := h
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεlt c₀ hc₀ B K A hA
  obtain ⟨C, X₀, hX⟩ := H ε hε hεlt c₀ hc₀ B K A hA
  refine ⟨32 * C, X₀, ?_⟩
  intro x hx N M Q₁ Q₂ Q₃ hN hM h1 h2 h3 hx1 hx2 a ha0 ha hsc α β γ l ν hα hβ hγ hl hν hαr
    hsw hγa hla hνa
  set b := C * x / Real.log x ^ A with hb
  set Pr : ℕ → Prop := AllPrimeFactorsGt (z0 x)
  set Pa : ℕ → Prop := fun q => q.Coprime a.natAbs
  set Pt : ℕ → Prop := fun _ => True
  have R0 : ∀ α β γ l ν : ℕ → ℂ, Adm Pr α → SiegelWalfiszAt α N B K → RealSeq α →
      Adm Pt β → RealSeq β → Adm Pa γ → RealSeq γ → Adm Pa l → RealSeq l →
      Adm Pa ν → RealSeq ν → ‖prop52Sum α β γ l ν N M Q₁ Q₂ Q₃ a‖ ≤ b := by
    rintro α β γ l ν hα hsw ⟨α', rfl⟩ hβ ⟨β', rfl⟩ hγ ⟨γ', rfl⟩ hl ⟨l', rfl⟩ hν ⟨ν', rfl⟩
    have nb : ∀ (u : ℕ → ℝ), (∀ n, ‖((u n : ℝ) : ℂ)‖ ≤ 1) → ∀ n, |u n| ≤ 1 := fun u hu n => by
      have := hu n; rwa [Complex.norm_real, Real.norm_eq_abs] at this
    have nz : ∀ (u : ℕ → ℝ) (P : ℕ → Prop), (∀ n, ((u n : ℝ) : ℂ) ≠ 0 → P n) →
        ∀ n, u n ≠ 0 → P n := fun u P hu n hn => hu n (by exact_mod_cast hn)
    exact hX x hx N M Q₁ Q₂ Q₃ hN hM h1 h2 h3 hx1 hx2 a ha0 ha hsc α' β' γ' l' ν'
      (nb _ hα.1) (nb _ hβ.1) (nb _ hγ.1) (nb _ hl.1) (nb _ hν.1) (nz _ _ hα.2) hsw
      (nz _ _ hγ.2) (nz _ _ hl.2) (nz _ _ hν.2)
  have R1 : ∀ α β γ l ν : ℕ → ℂ, Adm Pr α → SiegelWalfiszAt α N B K →
      Adm Pt β → RealSeq β → Adm Pa γ → RealSeq γ → Adm Pa l → RealSeq l →
      Adm Pa ν → RealSeq ν → ‖prop52Sum α β γ l ν N M Q₁ Q₂ Q₃ a‖ ≤ 2 * b := by
    intro α β γ l ν hα hsw hβ rβ hγ rγ hl rl hν rν
    rw [split_seq α, lin1]
    exact norm_add_I_mul_le
      (R0 _ _ _ _ _ (adm_reS hα).1 (sw_reS hsw) (adm_reS hα).2 hβ rβ hγ rγ hl rl hν rν)
      (R0 _ _ _ _ _ (adm_imS hα).1 (sw_imS hsw) (adm_imS hα).2 hβ rβ hγ rγ hl rl hν rν)
  have R2 : ∀ α β γ l ν : ℕ → ℂ, Adm Pr α → SiegelWalfiszAt α N B K →
      Adm Pt β → Adm Pa γ → RealSeq γ → Adm Pa l → RealSeq l →
      Adm Pa ν → RealSeq ν → ‖prop52Sum α β γ l ν N M Q₁ Q₂ Q₃ a‖ ≤ 2 * (2 * b) := by
    intro α β γ l ν hα hsw hβ hγ rγ hl rl hν rν
    rw [split_seq β, lin2]
    exact norm_add_I_mul_le
      (R1 _ _ _ _ _ hα hsw (adm_reS hβ).1 (adm_reS hβ).2 hγ rγ hl rl hν rν)
      (R1 _ _ _ _ _ hα hsw (adm_imS hβ).1 (adm_imS hβ).2 hγ rγ hl rl hν rν)
  have R3 : ∀ α β γ l ν : ℕ → ℂ, Adm Pr α → SiegelWalfiszAt α N B K →
      Adm Pt β → Adm Pa γ → Adm Pa l → RealSeq l →
      Adm Pa ν → RealSeq ν → ‖prop52Sum α β γ l ν N M Q₁ Q₂ Q₃ a‖ ≤ 2 * (2 * (2 * b)) := by
    intro α β γ l ν hα hsw hβ hγ hl rl hν rν
    rw [split_seq γ, lin3]
    exact norm_add_I_mul_le
      (R2 _ _ _ _ _ hα hsw hβ (adm_reS hγ).1 (adm_reS hγ).2 hl rl hν rν)
      (R2 _ _ _ _ _ hα hsw hβ (adm_imS hγ).1 (adm_imS hγ).2 hl rl hν rν)
  have R4 : ∀ α β γ l ν : ℕ → ℂ, Adm Pr α → SiegelWalfiszAt α N B K →
      Adm Pt β → Adm Pa γ → Adm Pa l →
      Adm Pa ν → RealSeq ν → ‖prop52Sum α β γ l ν N M Q₁ Q₂ Q₃ a‖ ≤
        2 * (2 * (2 * (2 * b))) := by
    intro α β γ l ν hα hsw hβ hγ hl hν rν
    rw [split_seq l, lin4]
    exact norm_add_I_mul_le
      (R3 _ _ _ _ _ hα hsw hβ hγ (adm_reS hl).1 (adm_reS hl).2 hν rν)
      (R3 _ _ _ _ _ hα hsw hβ hγ (adm_imS hl).1 (adm_imS hl).2 hν rν)
  have R5 : ∀ α β γ l ν : ℕ → ℂ, Adm Pr α → SiegelWalfiszAt α N B K →
      Adm Pt β → Adm Pa γ → Adm Pa l →
      Adm Pa ν → ‖prop52Sum α β γ l ν N M Q₁ Q₂ Q₃ a‖ ≤
        2 * (2 * (2 * (2 * (2 * b)))) := by
    intro α β γ l ν hα hsw hβ hγ hl hν
    rw [split_seq ν, lin5]
    exact norm_add_I_mul_le
      (R4 _ _ _ _ _ hα hsw hβ hγ hl (adm_reS hν).1 (adm_reS hν).2)
      (R4 _ _ _ _ _ hα hsw hβ hγ hl (adm_imS hν).1 (adm_imS hν).2)
  have := R5 α β γ l ν ⟨hα, hαr⟩ hsw ⟨hβ, fun _ _ => trivial⟩ ⟨hγ, hγa⟩ ⟨hl, hla⟩ ⟨hν, hνa⟩
  calc _ ≤ _ := this
    _ = 32 * C * x / Real.log x ^ A := by rw [hb]; ring

end

end Goldbach1745928.V7.Lichtman
