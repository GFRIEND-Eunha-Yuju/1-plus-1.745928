import Goldbach1745928.V7.Lichtman.DispersionChainU
import Goldbach1745928.V7.Lichtman.DispersionCS
import Goldbach1745928.V7.Lichtman.DispersionE1Weil

/-!
# Cauchy–Schwarz step of Prop 4.5 with the diagonal `mn = a` removed

`DispBound` (DispersionCS.lean) is false when `a ≍ x` and the level is large (math issue 3 in
`notes/sinb2.md`: the terms `mn = a` make `dispInner` of size `SR`). Here the terms `mn = a`
are removed from `coreSum` before Cauchy–Schwarz (they contribute `≤ 2τ(|a|)·#moduli ≤ x^{1-6ε}`),
giving `prop45U_of_dispBoundX : DispBoundX → Prop45U`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- `dispW` with the diagonal `mn = a` removed. -/
def dispWX (a : ℤ) (m n k : ℕ) : ℂ :=
  if ((m * n : ℕ) : ℤ) = a then 0 else dispW a m n k

/-- `dispInner` with the diagonal removed. -/
def dispInnerX (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N S R : ℝ) (q e f m : ℕ) : ℂ :=
  ∑ s ∈ dyadic S, ∑ r ∈ dyadic R, ((c e s * c' f r : ℝ) : ℂ) *
    ∑ n ∈ dyadic N, (α n : ℂ) * dispWX a m n (q * (e * f) * (s * r))

/-- The smoothed dispersion sum without the diagonal. -/
def dispSumX (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M Q E F S R : ℝ) : ℝ :=
  ∑ q ∈ (dyadic Q).filter (fun q => q.Coprime a.natAbs), ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
    ∑ m ∈ mRange M, psi0 ((m : ℝ) / M) * ‖dispInnerX α c c' a N S R q e f m‖ ^ 2

/-- **Dispersion bound** without the diagonal, gap exponent `Cl` chosen per `x`. -/
def DispBoundX : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∀ c₀ : ℝ, 1 ≤ c₀ →
  ∀ (B : ℕ) (K : ℝ → ℝ),
  ∀ A : ℝ, 0 < A →
  ∃ C K' X₀ : ℝ, 0 ≤ C ∧ 0 ≤ K' ∧ ∀ x : ℝ, X₀ ≤ x → ∃ Cl : ℝ,
  ∀ (N M Q E F S R : ℝ) (a : ℤ), CoreScales ε c₀ x N M Q E F S R a →
  ∀ (α β γ : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ), CoreCoeffs x a α β γ c c' →
    SiegelWalfiszAt (fun n => (α n : ℂ)) N B K →
    dispSumX α c c' a N M Q E F S R ≤
      C * x ^ 2 / (Q * E * F * M * Real.log x ^ (2 * A)) +
        K' * M * Real.log x ^ K' *
          (‖dispE1 α c c' a N M Q E F S R (dispH1 ε x M Q E F S R)‖ +
            ‖dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x‖)

theorem norm_dispW_le (a : ℤ) (m n k : ℕ) : ‖dispW a m n k‖ ≤ 2 := by
  unfold dispW
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(if ((m * n : ℕ) : ℤ) ≡ a [ZMOD (k : ℤ)] then (1 : ℂ) else 0)‖ ≤ 1 := by
    split_ifs <;> simp
  have h2 : ‖(if (m * n).Coprime k then (1 : ℂ) else 0) / (k.totient : ℂ)‖ ≤ 1 := by
    rw [norm_div]
    rcases Nat.eq_zero_or_pos k.totient with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ ‖(k.totient : ℂ)‖ := by
        rw [Complex.norm_natCast]; exact_mod_cast h
      rw [div_le_one (by linarith)]
      refine le_trans ?_ this
      split_ifs <;> simp
  linarith

/-- Pointwise: `dispInner - dispInnerX` only sees `mn = a`. -/
theorem norm_dispInner_sub_le (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N S R : ℝ)
    (hα : ∀ n, |α n| ≤ 1) (hc : ∀ e s, |c e s| ≤ 1) (hc' : ∀ f r, |c' f r| ≤ 1)
    (q e f m : ℕ) :
    ‖dispInner α c c' a N S R q e f m - dispInnerX α c c' a N S R q e f m‖ ≤
      ∑ _s ∈ dyadic S, ∑ _r ∈ dyadic R, ∑ n ∈ dyadic N,
        (if ((m * n : ℕ) : ℤ) = a then (2 : ℝ) else 0) := by
  unfold dispInner dispInnerX
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun s _ => ?_)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
  rw [← mul_sub, ← sum_sub_distrib, norm_mul]
  have hcc : ‖((c e s * c' f r : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_one₀ (hc e s) (abs_nonneg _) (hc' f r)
  have hin : ‖∑ n ∈ dyadic N, ((α n : ℂ) * dispW a m n (q * (e * f) * (s * r)) -
      (α n : ℂ) * dispWX a m n (q * (e * f) * (s * r)))‖ ≤
      ∑ n ∈ dyadic N, (if ((m * n : ℕ) : ℤ) = a then (2 : ℝ) else 0) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
    unfold dispWX
    split_ifs with h
    · rw [mul_zero, sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have := norm_dispW_le a m n (q * (e * f) * (s * r))
      have h1 := hα n
      nlinarith [abs_nonneg (α n), norm_nonneg (dispW a m n (q * (e * f) * (s * r)))]
    · simp
  calc _ ≤ 1 * ∑ n ∈ dyadic N, (if ((m * n : ℕ) : ℤ) = a then (2 : ℝ) else 0) :=
        mul_le_mul hcc hin (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- `#{(m, n) : mn = a} ≤ τ(|a|)`. -/
theorem card_mn_eq_le (Ms Ns : Finset ℕ) (a : ℤ) (hM : ∀ m ∈ Ms, 1 ≤ m)
    (hN : ∀ n ∈ Ns, 1 ≤ n) :
    ∑ m ∈ Ms, ∑ n ∈ Ns, (if ((m * n : ℕ) : ℤ) = a then (1 : ℝ) else 0) ≤
      (a.natAbs.divisors.card : ℝ) := by
  have h1 : ∀ m ∈ Ms, ∑ n ∈ Ns, (if ((m * n : ℕ) : ℤ) = a then (1 : ℝ) else 0) ≤
      if m ∈ a.natAbs.divisors then 1 else 0 := by
    intro m hm
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    have hcard : (Ns.filter (fun n => ((m * n : ℕ) : ℤ) = a)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro n₁ h₁ n₂ h₂
      rw [mem_filter] at h₁ h₂
      have := h₁.2.trans h₂.2.symm
      have h' : m * n₁ = m * n₂ := by exact_mod_cast this
      exact Nat.eq_of_mul_eq_mul_left (hM m hm) h'
    split_ifs with hd
    · exact_mod_cast hcard
    · have : Ns.filter (fun n => ((m * n : ℕ) : ℤ) = a) = ∅ := by
        rw [filter_eq_empty_iff]
        intro n _ hn
        apply hd
        rw [Nat.mem_divisors]
        refine ⟨⟨n, ?_⟩, ?_⟩
        · have : a.natAbs = m * n := by rw [← hn]; exact Int.natAbs_natCast _
          exact this
        · intro h0
          rw [Int.natAbs_eq_zero] at h0
          rw [h0] at hn
          have : m * n = 0 := by exact_mod_cast hn
          have := hM m hm; have := hN n ‹_›
          have : 0 < m * n := Nat.mul_pos (by omega) (by omega)
          omega
      rw [this]; simp
  calc _ ≤ ∑ m ∈ Ms, (if m ∈ a.natAbs.divisors then (1 : ℝ) else 0) := sum_le_sum h1
    _ = ((Ms.filter (· ∈ a.natAbs.divisors)).card : ℝ) := by
        rw [← sum_filter]; simp
    _ ≤ _ := by
        exact_mod_cast card_le_card (fun m hm => (mem_filter.mp hm).2)

/-- Total size of the diagonal. -/
theorem diag_total (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (N M S R : ℝ) (hM : 0 ≤ M)
    (hN : 0 ≤ N)
    (hα : ∀ n, |α n| ≤ 1) (hc : ∀ e s, |c e s| ≤ 1) (hc' : ∀ f r, |c' f r| ≤ 1)
    (Qs Es Fs : Finset ℕ) :
    ∑ q ∈ Qs, ∑ e ∈ Es, ∑ f ∈ Fs, ∑ m ∈ dyadic M,
      ‖dispInner α c c' a N S R q e f m - dispInnerX α c c' a N S R q e f m‖ ≤
      2 * (Qs.card * Es.card * Fs.card * (dyadic S).card * (dyadic R).card : ℝ) *
        (a.natAbs.divisors.card : ℝ) := by
  set g : ℕ → ℕ → ℝ := fun m n => if ((m * n : ℕ) : ℤ) = a then (2 : ℝ) else 0 with hg
  have hpos : ∀ x ∈ dyadic M, 1 ≤ x := by
    intro x hx; have := (mem_dyadic hM).mp hx
    have : (0 : ℝ) < x := by linarith [this.1]
    exact_mod_cast this
  have hposN : ∀ x ∈ dyadic N, 1 ≤ x := by
    intro x hx; have := (mem_dyadic hN).mp hx
    have : (0 : ℝ) < x := by linarith [this.1]
    exact_mod_cast this
  have hcnt := card_mn_eq_le (dyadic M) (dyadic N) a hpos hposN
  have hm : ∑ m ∈ dyadic M, ∑ _s ∈ dyadic S, ∑ _r ∈ dyadic R, ∑ n ∈ dyadic N, g m n ≤
      ((dyadic S).card * (dyadic R).card : ℝ) * (2 * (a.natAbs.divisors.card : ℝ)) := by
    have : ∀ m, ∑ _s ∈ dyadic S, ∑ _r ∈ dyadic R, ∑ n ∈ dyadic N, g m n =
        ((dyadic S).card * (dyadic R).card : ℝ) *
          (2 * ∑ n ∈ dyadic N, (if ((m * n : ℕ) : ℤ) = a then (1 : ℝ) else 0)) := by
      intro m
      simp only [sum_const, nsmul_eq_mul, hg, mul_sum]
      try rw [mul_sum, mul_sum]
      apply sum_congr rfl; intro n _
      split_ifs <;> ring
    simp_rw [this, ← mul_sum]
    gcongr
  calc _ ≤ ∑ q ∈ Qs, ∑ e ∈ Es, ∑ f ∈ Fs, ∑ m ∈ dyadic M,
        ∑ _s ∈ dyadic S, ∑ _r ∈ dyadic R, ∑ n ∈ dyadic N, g m n :=
        sum_le_sum fun q _ => sum_le_sum fun e _ => sum_le_sum fun f _ => sum_le_sum fun m _ =>
          norm_dispInner_sub_le α c c' a N S R hα hc hc' q e f m
    _ ≤ ∑ q ∈ Qs, ∑ e ∈ Es, ∑ f ∈ Fs,
        ((dyadic S).card * (dyadic R).card : ℝ) * (2 * (a.natAbs.divisors.card : ℝ)) :=
        sum_le_sum fun q _ => sum_le_sum fun e _ => sum_le_sum fun f _ => hm
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-- Triangle inequality: `coreSum` is bounded by the `dispInnerX` sums plus the diagonal. -/
theorem coreSum_le_X {x : ℝ} {N M Q E F S R : ℝ} {a : ℤ} {α β γ : ℕ → ℝ} {c c' : ℕ → ℕ → ℝ}
    (hcf : CoreCoeffs x a α β γ c c') :
    ‖coreSum α β γ c c' N M Q E F S R a‖ ≤
      ∑ q ∈ (dyadic Q).filter (fun q => q.Coprime a.natAbs), ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
        ∑ m ∈ dyadic M, ‖dispInnerX α c c' a N S R q e f m‖ +
      ∑ q ∈ (dyadic Q).filter (fun q => q.Coprime a.natAbs), ∑ e ∈ dyadic E, ∑ f ∈ dyadic F,
        ∑ m ∈ dyadic M,
          ‖dispInner α c c' a N S R q e f m - dispInnerX α c c' a N S R q e f m‖ := by
  simp only [← sum_add_distrib]
  rw [coreSum_eq_inner, ← Finset.sum_filter_of_ne (p := fun q => q.Coprime a.natAbs)]
  · refine (norm_sum_le _ _).trans (sum_le_sum fun q _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have := mul_le_one₀ (hcf.hγ q) (abs_nonneg _) (hcf.hβ m)
    have htri : ‖dispInner α c c' a N S R q e f m‖ ≤ ‖dispInnerX α c c' a N S R q e f m‖ +
        ‖dispInner α c c' a N S R q e f m - dispInnerX α c c' a N S R q e f m‖ := by
      have := norm_add_le (dispInnerX α c c' a N S R q e f m)
        (dispInner α c c' a N S R q e f m - dispInnerX α c c' a N S R q e f m)
      rwa [add_sub_cancel] at this
    calc _ ≤ 1 * ‖dispInner α c c' a N S R q e f m‖ :=
          mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact htri
  · intro q _ hne
    by_contra hq
    apply hne
    have : γ q = 0 := by by_contra h0; exact hq (hcf.hγa q h0)
    simp [this]

/-- `Q E F S R ≤ 2 x^{1-8ε}` from `CoreScales`. -/
theorem coreScales_QEFSR {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε : 0 < ε)
    (hs : CoreScales ε c₀ x N M Q E F S R a) :
    Q * E * F * S * R ≤ 2 * x ^ (1 - 8 * ε) := by
  have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF; have hS := hs.hS; have hR := hs.hR
  have hN := hs.hN
  have hx0 : 0 < x := by linarith
  have hxe : 0 < x ^ ε := Real.rpow_pos_of_pos hx0 _
  have h1 : Q * x ^ ε < N := by have := hs.hQN; rwa [lt_div_iff₀ hxe] at this
  have hNR : 1 / 2 ≤ N * R := by nlinarith
  have hNSR : N * (S * R) ≤ 2 * x ^ (1 - 15 * ε / 2) := by
    have h2 : N * (S * R) ≤ 2 * (N ^ 2 * R ^ 2 * S) := by
      have : N ^ 2 * R ^ 2 * S = (N * R) * (N * (S * R)) := by ring
      rw [this]
      have : 0 ≤ N * (S * R) := by positivity
      nlinarith
    linarith [hs.h51a]
  have hEF := hs.hEF
  have hSR : 0 ≤ S * R := by positivity
  have hEF0 : 0 ≤ E * F := by positivity
  have key : Q * E * F * S * R * x ^ ε ≤ x ^ (ε / 1000) * (2 * x ^ (1 - 15 * ε / 2)) := by
    calc Q * E * F * S * R * x ^ ε = (Q * x ^ ε) * (E * F) * (S * R) := by ring
      _ ≤ N * (E * F) * (S * R) := by gcongr
      _ = (E * F) * (N * (S * R)) := by ring
      _ ≤ x ^ (ε / 1000) * (2 * x ^ (1 - 15 * ε / 2)) := by gcongr
  have e1 : x ^ (ε / 1000) * (2 * x ^ (1 - 15 * ε / 2)) =
      2 * x ^ (1 - 8 * ε) * x ^ ε * x ^ (ε / 2 + ε / 1000 - ε) := by
    rw [mul_assoc (2 * x ^ (1 - 8 * ε)), ← Real.rpow_add hx0, mul_assoc 2,
      ← Real.rpow_add hx0]
    rw [mul_comm, mul_assoc, ← Real.rpow_add hx0]; ring_nf
  have hsmall : x ^ (ε / 2 + ε / 1000 - ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
  rw [e1] at key
  have : 0 < 2 * x ^ (1 - 8 * ε) * x ^ ε := by positivity
  have := le_of_mul_le_mul_right (key.trans (mul_le_of_le_one_right this.le hsmall)) hxe
  exact this

/-- The diagonal is `≤ 648 Cτ x^{1-6ε}`. -/
theorem diag_scale {ε c₀ x N M Q E F S R : ℝ} {a : ℤ} (hx : 1 ≤ x) (hε : 0 < ε) (hε1 : ε < 1)
    (hs : CoreScales ε c₀ x N M Q E F S R a) {Cτ : ℝ} (hCτ : 0 < Cτ)
    (hτ : ∀ n : ℕ, 0 < n → (n.divisors.card : ℝ) ≤ Cτ * (n : ℝ) ^ ε) :
    2 * (((dyadic Q).filter (fun q => q.Coprime a.natAbs)).card * (dyadic E).card *
      (dyadic F).card * (dyadic S).card * (dyadic R).card : ℝ) *
        (a.natAbs.divisors.card : ℝ) ≤ 648 * Cτ * x ^ (1 - 6 * ε) := by
  have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF; have hS := hs.hS; have hR := hs.hR
  have hx0 : 0 < x := by linarith
  have hE0 : 0 < E := by linarith
  have hF0 : 0 < F := by linarith
  have hS0 : 0 < S := by linarith
  have hR0 : 0 < R := by linarith
  have c1 : (((dyadic Q).filter (fun q => q.Coprime a.natAbs)).card : ℝ) ≤ 2 * Q := by
    have := card_dyadic_le_two hQ
    have h2 : (((dyadic Q).filter (fun q => q.Coprime a.natAbs)).card : ℝ) ≤ (dyadic Q).card := by
      exact_mod_cast card_filter_le _ _
    linarith
  have c2 : ((dyadic E).card : ℝ) ≤ 3 * E :=
    card_dyadic_le_mul hE (by rw [div_le_iff₀ hE0]; linarith)
  have c3 : ((dyadic F).card : ℝ) ≤ 3 * F :=
    card_dyadic_le_mul hF (by rw [div_le_iff₀ hF0]; linarith)
  have c4 : ((dyadic S).card : ℝ) ≤ 3 * S :=
    card_dyadic_le_mul hS (by rw [div_le_iff₀ hS0]; linarith)
  have c5 : ((dyadic R).card : ℝ) ≤ 3 * R :=
    card_dyadic_le_mul hR (by rw [div_le_iff₀ hR0]; linarith)
  have ha0 : 0 < a.natAbs := Int.natAbs_pos.mpr hs.ha₀
  have hτa := hτ _ ha0
  have hacast : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hacast] at hτa
  have ha1 : 1 ≤ |(a : ℝ)| := by rw [← hacast]; exact_mod_cast ha0
  have hapow : |(a : ℝ)| ^ ε ≤ x ^ (2 * ε) := by
    calc |(a : ℝ)| ^ ε ≤ (x ^ (1 + ε / 4)) ^ ε :=
          Real.rpow_le_rpow (by linarith) hs.ha.le hε.le
      _ = x ^ ((1 + ε / 4) * ε) := by rw [← Real.rpow_mul hx0.le]
      _ ≤ x ^ (2 * ε) := Real.rpow_le_rpow_of_exponent_le hx (by nlinarith)
  have hP := coreScales_QEFSR hx hε hs
  have hprod : (((dyadic Q).filter (fun q => q.Coprime a.natAbs)).card * (dyadic E).card *
      (dyadic F).card * (dyadic S).card * (dyadic R).card : ℝ) ≤ 162 * (Q * E * F * S * R) := by
    calc _ ≤ (2 * Q) * (3 * E) * (3 * F) * (3 * S) * (3 * R) := by gcongr
      _ = 162 * (Q * E * F * S * R) := by ring
  have hx2 : x ^ (1 - 8 * ε) * x ^ (2 * ε) = x ^ (1 - 6 * ε) := by
    rw [← Real.rpow_add hx0]; ring_nf
  calc _ ≤ 2 * (162 * (Q * E * F * S * R)) * (Cτ * x ^ (2 * ε)) := by
        gcongr
        exact hτa.trans (mul_le_mul_of_nonneg_left hapow hCτ.le)
    _ ≤ 2 * (162 * (2 * x ^ (1 - 8 * ε))) * (Cτ * x ^ (2 * ε)) := by gcongr
    _ = 648 * Cτ * (x ^ (1 - 8 * ε) * x ^ (2 * ε)) := by ring
    _ = _ := by rw [hx2]

theorem prop45U_of_dispBoundX (h : DispBoundX) : Prop45U := by
  obtain ⟨ε₀, hε₀, H⟩ := h
  refine ⟨min ε₀ 1, lt_min hε₀ one_pos, ?_⟩
  intro ε hε hεlt' c₀ hc₀ B K A hA
  have hεlt : ε < ε₀ := lt_of_lt_of_le hεlt' (min_le_left _ _)
  have hε1 : ε < 1 := lt_of_lt_of_le hεlt' (min_le_right _ _)
  obtain ⟨C, K', X₀, hC, hK', hX⟩ := H ε hε hεlt c₀ hc₀ B K A hA
  obtain ⟨Cτ, hCτ, hτ⟩ := card_divisors_le_rpow hε
  obtain ⟨X₅, hX₅⟩ := eventually_mul_log_rpow_le_rpow (648 * Cτ) A (6 * ε) (by positivity)
  set K'' : ℝ := 6 * Real.sqrt K' + K' / 2 + 1 with hK''
  refine ⟨6 * Real.sqrt C + 1, K'', max (max X₀ X₅) 3, ?_⟩
  intro x hx
  obtain ⟨Cl, hXCl⟩ := hX x (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx)
  refine ⟨Cl, ?_⟩
  intro N M Q E F S R a hs α β γ c c' hcf hsw
  have hx3 : 3 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < Real.log x := by linarith
  have hd := hXCl N M Q E F S R a hs α β γ c c' hcf hsw
  set e1 := ‖dispE1 α c c' a N M Q E F S R (dispH1 ε x M Q E F S R)‖ with he1
  set e2 := ‖dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x‖ with he2
  set Qf := (dyadic Q).filter (fun q => q.Coprime a.natAbs) with hQf
  set v : ℕ → ℕ → ℕ → ℕ → ℝ := fun q e f m => ‖dispInnerX α c c' a N S R q e f m‖ with hv
  have hN := hs.hN; have hM := hs.hM; have hQ := hs.hQ
  have hE := hs.hE; have hF := hs.hF
  have hE0 : 0 < E := by linarith
  have hF0 : 0 < F := by linarith
  -- triangle inequality, diagonal split off
  set Dg := ∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ dyadic M,
      ‖dispInner α c c' a N S R q e f m - dispInnerX α c c' a N S R q e f m‖ with hDg
  have htri : ‖coreSum α β γ c c' N M Q E F S R a‖ ≤
      ∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ dyadic M, v q e f m + Dg :=
    coreSum_le_X hcf
  have hDg : Dg ≤ x / Real.log x ^ A := by
    have h1 := diag_total α c c' a N M S R (by linarith) (by linarith) hcf.hα hcf.hc hcf.hc'
      Qf (dyadic E) (dyadic F)
    have h2 := diag_scale (by linarith) hε hε1 hs hCτ hτ
    have hx5 : X₅ ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
    have h3 := hX₅ x hx5
    have hLA : 0 < Real.log x ^ A := Real.rpow_pos_of_pos hL0 _
    have h4 : 648 * Cτ * x ^ (1 - 6 * ε) ≤ x / Real.log x ^ A := by
      rw [le_div_iff₀ hLA]
      have e : x ^ (1 - 6 * ε) * x ^ (6 * ε) = x := by
        rw [← Real.rpow_add hx0]; simp
      have hx6 : 0 < x ^ (1 - 6 * ε) := Real.rpow_pos_of_pos hx0 _
      calc 648 * Cτ * x ^ (1 - 6 * ε) * Real.log x ^ A
          = x ^ (1 - 6 * ε) * (648 * Cτ * Real.log x ^ A) := by ring
        _ ≤ x ^ (1 - 6 * ε) * x ^ (6 * ε) := by gcongr
        _ = x := e
    exact (h1.trans h2).trans h4
  -- Cauchy–Schwarz
  set P : ℝ := (Qf.card * (dyadic E).card * (dyadic F).card * (dyadic M).card : ℝ) with hP
  have hcs := sq_sum4_le Qf (dyadic E) (dyadic F) (dyadic M) v
  have hext : ∑ q ∈ Qf, ∑ e ∈ dyadic E, ∑ f ∈ dyadic F, ∑ m ∈ dyadic M, v q e f m ^ 2 ≤
      dispSumX α c c' a N M Q E F S R := by
    unfold dispSumX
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
      _ ≤ P * dispSumX α c c' a N M Q E F S R := mul_le_mul_of_nonneg_left hext hP0
      _ ≤ P * (D1 + D2) := mul_le_mul_of_nonneg_left hd hP0
      _ = P * D1 + P * D2 := by ring
      _ ≤ a1 ^ 2 + b1 ^ 2 := add_le_add hkey1 hkey2
      _ ≤ (a1 + b1) ^ 2 := by
          have := mul_nonneg ha10 hb10
          rw [add_sq]; linarith
  have hTle : T ≤ a1 + b1 := (pow_le_pow_iff_left₀ hT0 (add_nonneg ha10 hb10) two_ne_zero).mp hfin
  have hL0' : 0 < L ^ A := hLA
  calc ‖coreSum α β γ c c' N M Q E F S R a‖ ≤ T + Dg := htri
    _ ≤ a1 + b1 + x / L ^ A := add_le_add hTle hDg
    _ = (6 * Real.sqrt C + 1) * x / Real.log x ^ A +
        K'' * M * Real.sqrt (Q * E * F) * Real.log x ^ K'' *
          (Real.sqrt e1 + Real.sqrt e2) := by rw [ha1, hb1]; ring



end

end Goldbach1745928.V7.Lichtman
