import Goldbach1745928.V7.Lichtman.DispersionChain

/-!
# Prop 4.5, step 1: Cauchy–Schwarz in `(q, e, f, m)` (Maynard I, proof of Prop 13.4)

`coreSum = ∑_{q,e,f} γ_q ∑_{m∼M} β_m · dispInner(q,e,f,m)` and Cauchy–Schwarz give
`‖coreSum‖² ≤ (#q #e #f #m) · dispSum`, where `dispSum` is the smoothed dispersion sum
`∑_{q∼Q,(q,a)=1} ∑_{e,f} ∑_m ψ₀(m/M) ‖dispInner‖²`.
Cauchy–Schwarz over `e, f` separately (not over `d = ef`) keeps `(e,f)` diagonal in
`E₁, E₂` (this is why `dispE1/dispE3` carry the same `(e,f)` twice).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- The weight `1_{mn ≡ a (k)} - 1_{(mn,k)=1}/φ(k)`. -/
def dispW (a : ℤ) (m n k : ℕ) : ℂ :=
  (if ((m * n : ℕ) : ℤ) ≡ a [ZMOD (k : ℤ)] then 1 else 0) -
    (if (m * n).Coprime k then 1 else 0) / (k.totient : ℂ)

/-- `∑_{s,r} c(e,s) c'(f,r) ∑_{n∼N} α_n w(m, n, qefsr)`. -/
def dispInner (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N S R : ℝ) (q e f m : ℕ) : ℂ :=
  ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, ((c e s * c' f r : ℝ) : ℂ) *
    ∑ n ∈ dyadic N, (α n : ℂ) * dispW a m n (q * (e * f) * (s * r))

/-- The range `1 ≤ m ≤ 3M` carrying `ψ₀(m/M)`. -/
def mRange (M : ℝ) : Finset ℕ := Icc 1 ⌊3 * M⌋₊

/-- The smoothed dispersion sum. -/
def dispSum (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R : ℝ) : ℝ :=
  ∑ q ∈ (dyadic Q).filter (fun q => q.Coprime a.natAbs), ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
    ∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * ‖dispInner α c c' a N S R q e f m‖ ^ 2

/-- **Dispersion bound** (the analytic content of Prop 4.5: Maynard I Lemmas 13.1–13.3
with `E = 1`): `dispSum ≤ C x²/(QEFM (log x)^{2A}) + K' M (log x)^{K'} (‖E₁‖ + ‖E₂‖)`. -/
def DispBound : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ c₀ : ℝ, 1 ≤ c₀ →
  ∀ (B : ℕ) (K : ℝ → ℝ),
  ∀ A : ℝ, 0 < A →
  ∃ Cl C K' X₀ : ℝ, 0 ≤ C ∧ 0 ≤ K' ∧ ∀ x : ℝ, X₀ ≤ x →
  ∀ (N M Q E F S R : ℝ) (a : ℤ), CoreScales ε c₀ x N M Q E F S R a →
  ∀ (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ), CoreCoeffs x a α β γ c c' →
    SiegelWalfiszAt (fun n => (α n : ℂ)) N B K →
    dispSum α c c' a N M Q E F S R ≤
      C * x ^ 2 / (Q * E * F * M * Real.log x ^ (2 * A)) +
        K' * M * Real.log x ^ K' *
          (‖dispE1 α c c' a N M Q E F S R (dispH1 ε x M Q E F S R)‖ +
            ‖dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x‖)

/-- `coreSum` regrouped with `m` outside the `(s, r, n)` sums. -/
theorem coreSum_eq_inner (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (N M Q E F S R : ℝ) (a : ℤ) :
    coreSum α β γ c c' N M Q E F S R a =
      ∑ q ∈ dyadic Q, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ dyadic M,
        ((γ q * β m : ℝ) : ℂ) * dispInner α c c' a N S R q e f m := by
  unfold coreSum dispInner lichtmanDelta dispW
  apply sum_congr rfl; intro q _; apply sum_congr rfl; intro e _
  apply sum_congr rfl; intro f _
  simp only [mul_sum]
  symm
  refine Finset.sum_comm.trans ?_
  apply sum_congr rfl; intro s _
  refine Finset.sum_comm.trans ?_
  apply sum_congr rfl; intro r _
  refine Finset.sum_comm.trans ?_
  apply sum_congr rfl; intro n _
  apply sum_congr rfl; intro m _
  push_cast
  ring

/-- Four-fold Cauchy–Schwarz. -/
theorem sq_sum4_le {ι₁ ι₂ ι₃ ι₄ : Type*} (A : Finset ι₁) (B : Finset ι₂) (C : Finset ι₃)
    (D : Finset ι₄) (g : ι₁ → ι₂ → ι₃ → ι₄ → ℝ) :
    (∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, g a b c d) ^ 2 ≤
      (A.card * B.card * C.card * D.card : ℝ) *
        ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, g a b c d ^ 2 := by
  have h1 := sq_sum_le_card_mul_sum_sq (s := A) (f := fun a => ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, g a b c d)
  have h2 : ∀ a, (∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, g a b c d) ^ 2 ≤
      (B.card * C.card * D.card : ℝ) * ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, g a b c d ^ 2 := by
    intro a
    have k1 := sq_sum_le_card_mul_sum_sq (s := B) (f := fun b => ∑ c ∈ C, ∑ d ∈ D, g a b c d)
    have k2 : ∀ b, (∑ c ∈ C, ∑ d ∈ D, g a b c d) ^ 2 ≤
        (C.card * D.card : ℝ) * ∑ c ∈ C, ∑ d ∈ D, g a b c d ^ 2 := by
      intro b
      have m1 := sq_sum_le_card_mul_sum_sq (s := C) (f := fun c => ∑ d ∈ D, g a b c d)
      have m2 : ∀ c, (∑ d ∈ D, g a b c d) ^ 2 ≤ (D.card : ℝ) * ∑ d ∈ D, g a b c d ^ 2 :=
        fun c => sq_sum_le_card_mul_sum_sq
      calc _ ≤ _ := m1
        _ ≤ (C.card : ℝ) * ∑ c ∈ C, (D.card : ℝ) * ∑ d ∈ D, g a b c d ^ 2 :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => m2 c) (by positivity)
        _ = _ := by rw [← mul_sum]; ring
    calc _ ≤ _ := k1
      _ ≤ (B.card : ℝ) * ∑ b ∈ B, (C.card * D.card : ℝ) * ∑ c ∈ C, ∑ d ∈ D, g a b c d ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => k2 b) (by positivity)
      _ = _ := by rw [← mul_sum]; ring
  calc _ ≤ _ := h1
    _ ≤ (A.card : ℝ) * ∑ a ∈ A, (B.card * C.card * D.card : ℝ) *
          ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, g a b c d ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => h2 a) (by positivity)
    _ = _ := by rw [← mul_sum]; ring

theorem psi0_nonneg (t : ℝ) : 0 ≤ psi0 t :=
  MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.dyadicCutoff_nonneg t

theorem psi0_eq_one {t : ℝ} (h1 : 1 ≤ t) (h2 : t ≤ 2) : psi0 t = 1 :=
  MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry.dyadicCutoff_eq_one ⟨h1, h2⟩

/-- Extending the `m`-sum with `ψ₀`. -/
theorem sum_dyadic_le_psi {M : ℝ} (hM : 1 ≤ M) (v : ℕ → ℝ) (hv : ∀ m, 0 ≤ v m) :
    ∑ m ∈ dyadic M, v m ≤ ∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * v m := by
  have hM0 : 0 < M := by linarith
  calc ∑ m ∈ dyadic M, v m = ∑ m ∈ dyadic M, psi0 ((m : ℝ) / M) * v m := by
        apply sum_congr rfl; intro m hm
        have h := (mem_dyadic hM0.le).mp hm
        rw [psi0_eq_one, one_mul]
        · rw [le_div_iff₀ hM0]; linarith [h.1]
        · rw [div_le_iff₀ hM0]; linarith [h.2]
    _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hm
          have h := (mem_dyadic hM0.le).mp hm
          unfold mRange
          rw [Finset.mem_Icc]
          constructor
          · have : (1 : ℝ) < m := by linarith [h.1]
            exact_mod_cast this.le
          · exact Nat.le_floor (by linarith [h.2])
        · intro m _ _; exact mul_nonneg (psi0_nonneg _) (hv m)

theorem card_dyadic_le_mul {E t : ℝ} (hE : 1 / 2 ≤ E) (ht : 1 / E ≤ t - 1) :
    ((dyadic E).card : ℝ) ≤ t * E := by
  have hE0 : 0 < E := by linarith
  have := card_dyadic_le hE0.le
  have h1 : 1 ≤ (t - 1) * E := by rwa [div_le_iff₀ hE0] at ht
  nlinarith

/-- **Cauchy–Schwarz step of Prop 4.5**: `DispBound → Prop45`. -/
theorem prop45_of_dispBound (h : DispBound) : Prop45 := by
  obtain ⟨ε₀, hε₀, H⟩ := h
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε hε hεlt c₀ hc₀ B K A hA
  obtain ⟨Cl, C, K', X₀, hC, hK', hX⟩ := H ε hε hεlt c₀ hc₀ B K A hA
  set K'' : ℝ := 6 * Real.sqrt K' + K' / 2 + 1 with hK''
  refine ⟨Cl, 6 * Real.sqrt C, K'', max X₀ 3, ?_⟩
  intro x hx N M Q E F S R a hs α β γ c c' hcf hsw
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < Real.log x := by linarith
  have hd := hX x (le_trans (le_max_left _ _) hx) N M Q E F S R a hs α β γ c c' hcf hsw
  set e1 := ‖dispE1 α c c' a N M Q E F S R (dispH1 ε x M Q E F S R)‖ with he1
  set e2 := ‖dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x‖ with he2
  set Qf := (dyadic Q).filter (fun q => q.Coprime a.natAbs) with hQf
  set v : ℕ → ℕ → ℕ → ℕ → ℝ := fun q e f m => ‖dispInner α c c' a N S R q e f m‖ with hv
  have hN := hs.hN; have hM := hs.hM; have hQ := hs.hQ
  have hE := hs.hE; have hF := hs.hF
  have hE0 : 0 < E := by linarith
  have hF0 : 0 < F := by linarith
  -- triangle inequality, restricting `q` to `(q,a) = 1`
  have htri : ‖coreSum α β γ c c' N M Q E F S R a‖ ≤
      ∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ dyadic M, v q e f m := by
    rw [coreSum_eq_inner, ← Finset.sum_filter_of_ne (p := fun q => q.Coprime a.natAbs)]
    · refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
      refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hv]
      have := mul_le_one₀ (hcf.hγ q) (abs_nonneg _) (hcf.hβ m)
      calc _ ≤ 1 * ‖dispInner α c c' a N S R q e f m‖ :=
            mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = _ := one_mul _
    · intro q _ hne
      by_contra hq
      apply hne
      have : γ q = 0 := by by_contra h0; exact hq (hcf.hγa q h0)
      simp [this]
  -- Cauchy–Schwarz
  set P : ℝ := (Qf.card * (dyadic E).card * (dyadic F).card * (dyadic M).card : ℝ) with hP
  have hcs := sq_sum4_le Qf (dyadic E) (dyadic F) (dyadic M) v
  have hext : ∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ dyadic M, v q e f m ^ 2 ≤
      dispSum α c c' a N M Q E F S R := by
    unfold dispSum
    exact sum_le_sum fun q _ => sum_le_sum fun e _ => sum_le_sum fun f _ =>
      sum_dyadic_le_psi hM _ (fun m => sq_nonneg _)
  have hP0 : 0 ≤ P := by positivity
  have hPb : P ≤ 36 * (Q * E * F * M) := by
    have h1 : (Qf.card : ℝ) ≤ 2 * Q := by
      have := card_dyadic_le_two hQ
      have h2 : (Qf.card : ℝ) ≤ (dyadic Q).card := by exact_mod_cast card_filter_le _ _
      linarith
    have h2 : ((dyadic E).card : ℝ) ≤ 3 * E :=
      card_dyadic_le_mul hE (by rw [div_le_iff₀ hE0]; linarith)
    have h3 : ((dyadic F).card : ℝ) ≤ 3 * F :=
      card_dyadic_le_mul hF (by rw [div_le_iff₀ hF0]; linarith)
    have h4 : ((dyadic M).card : ℝ) ≤ 2 * M := by
      have := card_dyadic_le (show 0 ≤ M by linarith); linarith
    calc P ≤ (2 * Q) * (3 * E) * (3 * F) * (2 * M) := by
          rw [hP]; gcongr
      _ = 36 * (Q * E * F * M) := by ring
  set T := ∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ dyadic M, v q e f m with hT
  have hT0 : 0 ≤ T := by
    rw [hT]; exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => norm_nonneg _
  set L := Real.log x with hLdef
  have hQEF : 0 < Q * E * F := by have : 0 < Q := by linarith
                                  positivity
  have hQEFM : 0 < Q * E * F * M := by have : 0 < M := by linarith
                                       positivity
  set D1 := C * x ^ 2 / (Q * E * F * M * L ^ (2 * A)) with hD1
  set D2 := K' * M * L ^ K' * (e1 + e2) with hD2
  have hLA : 0 < L ^ A := Real.rpow_pos_of_pos hL0 _
  have hL2A : L ^ (2 * A) = (L ^ A) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]; ring_nf
  have hD10 : 0 ≤ D1 := by rw [hD1]; positivity
  have he10 : 0 ≤ e1 := norm_nonneg _
  have he20 : 0 ≤ e2 := norm_nonneg _
  have hD20 : 0 ≤ D2 := by rw [hD2]; have : 0 ≤ L ^ K' := Real.rpow_nonneg hL0.le _
                           have : 0 ≤ M := by linarith
                           positivity
  set a1 := 6 * Real.sqrt C * x / L ^ A with ha1
  set b1 := K'' * M * Real.sqrt (Q * E * F) * L ^ K'' * (Real.sqrt e1 + Real.sqrt e2) with hb1
  have hK''0 : 0 ≤ K'' := by have := Real.sqrt_nonneg K'; linarith
  have ha10 : 0 ≤ a1 := by rw [ha1]; positivity
  have hb10 : 0 ≤ b1 := by
    rw [hb1]; have : 0 ≤ L ^ K'' := Real.rpow_nonneg hL0.le _
    have : 0 ≤ M := by linarith
    positivity
  have hkey1 : P * D1 ≤ a1 ^ 2 := by
    calc P * D1 ≤ 36 * (Q * E * F * M) * D1 := mul_le_mul_of_nonneg_right hPb hD10
      _ = 36 * C * x ^ 2 / (L ^ A) ^ 2 := by
          rw [hD1, hL2A]; field_simp
      _ = a1 ^ 2 := by
          rw [ha1, div_pow, mul_pow, mul_pow, Real.sq_sqrt hC]; ring
  have hkey2 : P * D2 ≤ b1 ^ 2 := by
    have hs : e1 + e2 ≤ (Real.sqrt e1 + Real.sqrt e2) ^ 2 := by
      rw [add_sq, Real.sq_sqrt he10, Real.sq_sqrt he20]
      have : 0 ≤ 2 * Real.sqrt e1 * Real.sqrt e2 := by positivity
      linarith
    have hK : 36 * K' ≤ K'' ^ 2 := by
      have : 36 * K' = (6 * Real.sqrt K') ^ 2 := by rw [mul_pow, Real.sq_sqrt hK']; ring
      rw [this]
      have h6 : 0 ≤ Real.sqrt K' := Real.sqrt_nonneg K'
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hLK : L ^ K' ≤ (L ^ K'') ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      apply Real.rpow_le_rpow_of_exponent_le hL1
      have h6 : 0 ≤ Real.sqrt K' := Real.sqrt_nonneg K'
      have : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [this]; linarith
    have hM0 : 0 ≤ M := by linarith
    have hLK0 : 0 ≤ L ^ K' := Real.rpow_nonneg hL0.le _
    calc P * D2 ≤ 36 * (Q * E * F * M) * D2 := mul_le_mul_of_nonneg_right hPb hD20
      _ = (36 * K') * (Q * E * F) * M ^ 2 * L ^ K' * (e1 + e2) := by rw [hD2]; ring
      _ ≤ K'' ^ 2 * (Q * E * F) * M ^ 2 * (L ^ K'') ^ 2 * (Real.sqrt e1 + Real.sqrt e2) ^ 2 := by
          gcongr
      _ = b1 ^ 2 := by
          rw [hb1, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hQEF.le]; ring
  have hfin : T ^ 2 ≤ (a1 + b1) ^ 2 := by
    calc T ^ 2 ≤ P * ∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ dyadic M,
          v q e f m ^ 2 := hcs
      _ ≤ P * dispSum α c c' a N M Q E F S R := mul_le_mul_of_nonneg_left hext hP0
      _ ≤ P * (D1 + D2) := mul_le_mul_of_nonneg_left hd hP0
      _ = P * D1 + P * D2 := by ring
      _ ≤ a1 ^ 2 + b1 ^ 2 := add_le_add hkey1 hkey2
      _ ≤ (a1 + b1) ^ 2 := by
          have := mul_nonneg ha10 hb10
          rw [add_sq]; linarith
  have hTle : T ≤ a1 + b1 := (pow_le_pow_iff_left₀ hT0 (by positivity) two_ne_zero).mp hfin
  calc ‖coreSum α β γ c c' N M Q E F S R a‖ ≤ T := htri
    _ ≤ a1 + b1 := hTle
    _ = 6 * Real.sqrt C * x / Real.log x ^ A +
        K'' * M * Real.sqrt (Q * E * F) * Real.log x ^ K'' *
          (Real.sqrt e1 + Real.sqrt e2) := by rw [ha1, hb1]

end

end Goldbach1745928.V7.Lichtman
