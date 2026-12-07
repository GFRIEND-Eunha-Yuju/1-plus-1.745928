import Goldbach1745928.V7.Lichtman.DispersionL46Outer
import Goldbach1745928.V7.Lichtman.DispersionL46Phase

/-!
# Lemma 4.6, step 2: `E₃` restricted to a cross-coprime set as a general outer sum

`dispE3N … 𝒩` is `dispE3` with the extra condition `(n₁r₂s₂, n₂) ∈ 𝒩`. With `d = ef`,
`o = (q,r₁,r₂,s₂,n₁,n₂)`, `w₀(o) = 1_{outerO, q > Q} c'(f,r₁)c(e,s₂)c'(f,r₂)α_{n₁}α_{n₂}/(qr₁r₂s₂S)`,
`l₀(s) = c(e,s)S/s` and `W_o(s,h) = ψ̂₀(hM/P) e(ah/(Pn₁))`, `P = qd·sr₁·s₂r₂`:
`dispE3N = ∑_o w₀(o) ∑_s 1_{(s,ac)=1} l₀(s) ∑_h W_o(s,h) e(ahf\overline{n₂r₁s}/(n₁r₂s₂))`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- `dispE3` with the extra condition `(n₁r₂s₂, n₂) ∈ 𝒩`. -/
def dispE3N (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (e f : ℕ) (N M Q S R H Cl x : ℝ)
    (𝒩 : Set (ℕ × ℕ)) : ℂ :=
  ∑ q ∈ (dyadic Q).filter (fun q => q.Coprime a.natAbs),
  ∑ s₁ ∈ dyadic S, ∑ r₁ ∈ dyadic R, ∑ s₂ ∈ dyadic S, ∑ r₂ ∈ dyadic R,
    if (s₁ * r₁).Coprime (a.natAbs * (s₂ * r₂)) ∧
        (s₂ * r₂).Coprime (a.natAbs * q * (e * f) * (s₁ * r₁)) then
      ((c e s₁ * c' f r₁ * c e s₂ * c' f r₂ : ℝ) : ℂ) /
          ((q * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℂ) *
        ∑ n₁ ∈ dyadic N, ∑ n₂ ∈ dyadic N,
          if n₁ ≡ n₂ [MOD q * (e * f)] ∧ n₁.Coprime (n₂ * q * (e * f) * (s₁ * r₁)) ∧
              n₂.Coprime (n₁ * q * (e * f) * (s₂ * r₂)) ∧
              N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂| ∧ (n₁ * r₂ * s₂, n₂) ∈ 𝒩 then
            ((α n₁ * α n₂ : ℝ) : ℂ) *
              ∑ h ∈ hRange H,
                psiHat ((h : ℝ) * M / ((q * (e * f) * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℝ)) *
                  eC ((a : ℝ) * h * (invMod (n₁ * (s₂ * r₂)) (q * (e * f) * (s₁ * r₁)) : ℝ) /
                        ((q * (e * f) * (s₁ * r₁) : ℕ) : ℝ) +
                      (a : ℝ) * h * (invMod (n₂ * q * (e * f) * (s₁ * r₁)) (s₂ * r₂) : ℝ) /
                        ((s₂ * r₂ : ℕ) : ℝ))
          else 0
    else 0

/-- The outer weight. -/
def w46 (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) (e f : ℕ) (N Q S R Cl x : ℝ)
    (𝒩 : Set (ℕ × ℕ)) (o : O6) : ℂ :=
  if outerO a (e * f) N (4 * R * S) Cl x 𝒩 o ∧ Q < o.1 then
    ((c' f o.2.1 * c e o.2.2.2.1 * c' f o.2.2.1 * α o.2.2.2.2.1 * α o.2.2.2.2.2 : ℝ) : ℂ) /
      (((o.1 * o.2.1 * o.2.2.1 * o.2.2.2.1 : ℕ) : ℂ) * (S : ℂ))
  else 0

/-- The inner coefficient `c(e,s)S/s`. -/
def l46 (c : ℕ → ℕ → ℝ) (e : ℕ) (S : ℝ) (s : ℕ) : ℂ :=
  if S < s then ((c e s * S / s : ℝ) : ℂ) else 0

/-- The weight `ψ̂₀(hM/P) e(ah/(Pn₁))`. -/
def W46 (a : ℤ) (e f : ℕ) (M : ℝ) (o : O6) (s : ℕ) (h : ℤ) : ℂ :=
  psiHat ((h : ℝ) * M / ((o.1 * (e * f) * (s * o.2.1) * (o.2.2.2.1 * o.2.2.1) : ℕ) : ℝ)) *
    eC ((a : ℝ) * h / (((o.1 * (e * f) * (s * o.2.1) * (o.2.2.2.1 * o.2.2.1) : ℕ) : ℝ) *
      o.2.2.2.2.1))

theorem fOf_spec {d q n₁ n₂ : ℕ} (h : n₁ ≡ n₂ [MOD q * d]) :
    (n₁ : ℤ) - n₂ = fOf d q n₁ n₂ * ((d * q : ℕ) : ℤ) := by
  unfold fOf
  have hd : ((d * q : ℕ) : ℤ) ∣ (n₁ : ℤ) - n₂ := by
    have := (Nat.modEq_iff_dvd.mp h.symm)
    rw [show d * q = q * d by ring]
    push_cast at this ⊢
    exact this
  rw [Int.ediv_mul_cancel hd]

/-- The condition equivalence (with `B₂ = 4RS`). -/
theorem cond46_iff (a : ℤ) (e f : ℕ) (N R S Cl x : ℝ) (𝒩 : Set (ℕ × ℕ))
    (q s₁ r₁ s₂ r₂ n₁ n₂ : ℕ) (hB : ((r₂ * s₂ : ℕ) : ℝ) ≤ 4 * R * S) :
    (((s₁ * r₁).Coprime (a.natAbs * (s₂ * r₂)) ∧
        (s₂ * r₂).Coprime (a.natAbs * q * (e * f) * (s₁ * r₁))) ∧
      (n₁ ≡ n₂ [MOD q * (e * f)] ∧ n₁.Coprime (n₂ * q * (e * f) * (s₁ * r₁)) ∧
        n₂.Coprime (n₁ * q * (e * f) * (s₂ * r₂)) ∧
        N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂| ∧ (n₁ * r₂ * s₂, n₂) ∈ 𝒩)) ↔
    (outerO a (e * f) N (4 * R * S) Cl x 𝒩 (q, r₁, r₂, s₂, n₁, n₂) ∧
      copO a (q, r₁, r₂, s₂, n₁, n₂) s₁) := by
  unfold outerO outerCond copO
  have e1 := Nat.coprime_comm (m := n₁) (n := s₁)
  have e2 := Nat.coprime_comm (m := s₂) (n := s₁)
  have e3 := Nat.coprime_comm (m := r₂) (n := s₁)
  simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, e1, e2, e3]
  constructor
  · intro h; refine ⟨⟨?_, ?_, hB, ?_⟩, ?_⟩ <;> tauto
  · intro h; tauto

/-- The pointwise identity. -/
theorem term46 (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) {e f : ℕ} {N M Q S R H Cl x : ℝ}
    (𝒩 : Set (ℕ × ℕ)) {q s₁ r₁ s₂ r₂ n₁ n₂ : ℕ}
    (he : 0 < e) (hf : 0 < f) (hq : 0 < q) (hs₁ : 0 < s₁) (hr₁ : 0 < r₁) (hs₂ : 0 < s₂)
    (hr₂ : 0 < r₂) (hn₁ : 0 < n₁) (hS : S ≠ 0)
    (hB : ((r₂ * s₂ : ℕ) : ℝ) ≤ 4 * R * S) (hQq : Q < q) (hSs : S < s₁) :
    (if (s₁ * r₁).Coprime (a.natAbs * (s₂ * r₂)) ∧
        (s₂ * r₂).Coprime (a.natAbs * q * (e * f) * (s₁ * r₁)) then
      ((c e s₁ * c' f r₁ * c e s₂ * c' f r₂ : ℝ) : ℂ) /
          ((q * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℂ) *
          (if n₁ ≡ n₂ [MOD q * (e * f)] ∧ n₁.Coprime (n₂ * q * (e * f) * (s₁ * r₁)) ∧
              n₂.Coprime (n₁ * q * (e * f) * (s₂ * r₂)) ∧
              N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂| ∧ (n₁ * r₂ * s₂, n₂) ∈ 𝒩 then
            ((α n₁ * α n₂ : ℝ) : ℂ) *
              ∑ h ∈ hRange H,
                psiHat ((h : ℝ) * M / ((q * (e * f) * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℝ)) *
                  eC ((a : ℝ) * h * (invMod (n₁ * (s₂ * r₂)) (q * (e * f) * (s₁ * r₁)) : ℝ) /
                        ((q * (e * f) * (s₁ * r₁) : ℕ) : ℝ) +
                      (a : ℝ) * h * (invMod (n₂ * q * (e * f) * (s₁ * r₁)) (s₂ * r₂) : ℝ) /
                        ((s₂ * r₂ : ℕ) : ℝ))
          else 0)
    else 0) =
      w46 α c c' a e f N Q S R Cl x 𝒩 (q, r₁, r₂, s₂, n₁, n₂) *
        ((if copO a (q, r₁, r₂, s₂, n₁, n₂) s₁ then l46 c e S s₁ else 0) *
          ∑ h ∈ hRange H, W46 a e f M (q, r₁, r₂, s₂, n₁, n₂) s₁ h *
            phO a (e * f) (q, r₁, r₂, s₂, n₁, n₂) s₁ h) := by
  have hiff := cond46_iff a e f N R S Cl x 𝒩 q s₁ r₁ s₂ r₂ n₁ n₂ hB
  by_cases hC : ((s₁ * r₁).Coprime (a.natAbs * (s₂ * r₂)) ∧
        (s₂ * r₂).Coprime (a.natAbs * q * (e * f) * (s₁ * r₁))) ∧
      (n₁ ≡ n₂ [MOD q * (e * f)] ∧ n₁.Coprime (n₂ * q * (e * f) * (s₁ * r₁)) ∧
        n₂.Coprime (n₁ * q * (e * f) * (s₂ * r₂)) ∧
        N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂| ∧ (n₁ * r₂ * s₂, n₂) ∈ 𝒩)
  · obtain ⟨ho, hcop⟩ := hiff.mp hC
    obtain ⟨hC1, hC2⟩ := hC
    rw [if_pos hC1, if_pos hC2]
    unfold w46
    rw [if_pos ⟨ho, hQq⟩, if_pos hcop]
    have hsum : ∀ h ∈ hRange H,
        psiHat ((h : ℝ) * M / ((q * (e * f) * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℝ)) *
          eC ((a : ℝ) * h * (invMod (n₁ * (s₂ * r₂)) (q * (e * f) * (s₁ * r₁)) : ℝ) /
                ((q * (e * f) * (s₁ * r₁) : ℕ) : ℝ) +
              (a : ℝ) * h * (invMod (n₂ * q * (e * f) * (s₁ * r₁)) (s₂ * r₂) : ℝ) /
                ((s₂ * r₂ : ℕ) : ℝ)) =
        W46 a e f M (q, r₁, r₂, s₂, n₁, n₂) s₁ h * phO a (e * f) (q, r₁, r₂, s₂, n₁, n₂) s₁ h := by
      intro h _
      have hc12 : (s₂ * r₂).Coprime (q * (e * f) * (s₁ * r₁)) :=
        Nat.Coprime.coprime_dvd_right ⟨a.natAbs, by ring⟩ hC1.2
      rw [e3_phase a h (fOf (e * f) q n₁ n₂) q (e * f) s₁ r₁ s₂ r₂ n₁ n₂ hq
        (Nat.mul_pos he hf) hs₁ hr₁ hs₂ hr₂ hn₁ hc12 hC2.2.1 hC2.2.2.1 (fOf_spec hC2.1)]
      unfold W46 phO
      simp only
      ring
    rw [Finset.sum_congr rfl hsum]
    generalize (∑ h ∈ hRange H, W46 a e f M (q, r₁, r₂, s₂, n₁, n₂) s₁ h *
      phO a (e * f) (q, r₁, r₂, s₂, n₁, n₂) s₁ h) = X
    simp only [l46, if_pos hSs]
    have hS' : (S : ℂ) ≠ 0 := by exact_mod_cast hS
    have h1 : ((s₁ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hs₁.ne'
    have h2 : ((q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have h3 : ((r₁ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hr₁.ne'
    have h4 : ((r₂ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hr₂.ne'
    have h5 : ((s₂ : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hs₂.ne'
    push_cast
    field_simp
  · have hR : ¬(outerO a (e * f) N (4 * R * S) Cl x 𝒩 (q, r₁, r₂, s₂, n₁, n₂) ∧
        copO a (q, r₁, r₂, s₂, n₁, n₂) s₁) := fun h => hC (hiff.mpr h)
    have hL : (if (s₁ * r₁).Coprime (a.natAbs * (s₂ * r₂)) ∧
        (s₂ * r₂).Coprime (a.natAbs * q * (e * f) * (s₁ * r₁)) then
      ((c e s₁ * c' f r₁ * c e s₂ * c' f r₂ : ℝ) : ℂ) /
          ((q * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℂ) *
          (if n₁ ≡ n₂ [MOD q * (e * f)] ∧ n₁.Coprime (n₂ * q * (e * f) * (s₁ * r₁)) ∧
              n₂.Coprime (n₁ * q * (e * f) * (s₂ * r₂)) ∧
              N / Real.log x ^ Cl ≤ |(n₁ : ℝ) - n₂| ∧ (n₁ * r₂ * s₂, n₂) ∈ 𝒩 then
            ((α n₁ * α n₂ : ℝ) : ℂ) *
              ∑ h ∈ hRange H,
                psiHat ((h : ℝ) * M / ((q * (e * f) * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℝ)) *
                  eC ((a : ℝ) * h * (invMod (n₁ * (s₂ * r₂)) (q * (e * f) * (s₁ * r₁)) : ℝ) /
                        ((q * (e * f) * (s₁ * r₁) : ℕ) : ℝ) +
                      (a : ℝ) * h * (invMod (n₂ * q * (e * f) * (s₁ * r₁)) (s₂ * r₂) : ℝ) /
                        ((s₂ * r₂ : ℕ) : ℝ))
          else 0)
    else 0) = 0 := by
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ hC
      · simp
      · rfl
    rw [hL]
    by_cases ho : outerO a (e * f) N (4 * R * S) Cl x 𝒩 (q, r₁, r₂, s₂, n₁, n₂)
    · have : ¬copO a (q, r₁, r₂, s₂, n₁, n₂) s₁ := fun h => hR ⟨ho, h⟩
      rw [if_neg this]; simp
    · unfold w46; rw [if_neg (fun h => ho h.1)]; simp

theorem perm6 {α β γ δ ε ζ : Type*} (A : Finset α) (B : Finset β) (C : Finset γ) (D : Finset δ)
    (E : Finset ε) (F : Finset ζ) (G : α → β → γ → δ → ε → ζ → ℂ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, ∑ f ∈ F, G a b c d e f =
      ∑ b ∈ B, ∑ d ∈ D, ∑ c ∈ C, ∑ e ∈ E, ∑ f ∈ F, ∑ a ∈ A, G a b c d e f := by
  calc _ = ∑ b ∈ B, ∑ a ∈ A, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, ∑ f ∈ F, G a b c d e f :=
        Finset.sum_comm
    _ = ∑ b ∈ B, ∑ c ∈ C, ∑ a ∈ A, ∑ d ∈ D, ∑ e ∈ E, ∑ f ∈ F, G a b c d e f :=
        Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
    _ = ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ e ∈ E, ∑ f ∈ F, G a b c d e f :=
        Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, ∑ a ∈ A, ∑ f ∈ F, G a b c d e f :=
        Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ =>
          Finset.sum_congr rfl (fun d _ => Finset.sum_comm)))
    _ = ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, ∑ e ∈ E, ∑ f ∈ F, ∑ a ∈ A, G a b c d e f :=
        Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ =>
          Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_comm))))
    _ = _ := Finset.sum_congr rfl (fun b _ => Finset.sum_comm)

/-- **Decomposition of `E₃` restricted to `𝒩` as a general outer sum.** -/
theorem dispE3N_eq (α : ℕ → ℝ) (c c' : ℕ → ℕ → ℝ) (a : ℤ) {e f : ℕ} {N M Q S R H Cl x : ℝ}
    (𝒩 : Set (ℕ × ℕ)) (he : 0 < e) (hf : 0 < f) (hQ : 0 ≤ Q) (hS : 0 < S) (hR : 0 ≤ R)
    (hN : 0 ≤ N) :
    dispE3N α c c' a e f N M Q S R H Cl x 𝒩 =
      ∑ o ∈ oBox a N Q (2 * Q) R S, w46 α c c' a e f N Q S R Cl x 𝒩 o *
        ∑ s ∈ dyadic S, ((if copO a o s then l46 c e S s else 0) *
          ∑ h ∈ hRange H, W46 a e f M o s h * phO a (e * f) o s h) := by
  unfold oBox
  simp only [Finset.sum_product]
  -- the `q`-ranges
  have hsub : (dyadic Q).filter (fun q => q.Coprime a.natAbs) ⊆ qSet a Q (2 * Q) := by
    intro q hq
    unfold qSet
    rw [Finset.mem_filter] at hq ⊢
    refine ⟨?_, hq.2⟩
    have := Finset.mem_Ioc.mp hq.1
    rw [Finset.mem_Icc]
    exact ⟨(Nat.ceil_le_floor_add_one Q).trans this.1, this.2⟩
  unfold dispE3N
  symm
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun q hq => ?_)
    have hq' := Finset.mem_filter.mp hq
    have hQq : Q < q := ((mem_dyadic hQ).mp hq'.1).1
    have hq0 : 0 < q := by exact_mod_cast hQ.trans_lt hQq
    -- RHS (LHS of `symm`) : sum over r₁ r₂ s₂ n₁ n₂ then s
    symm
    simp_rw [ite_mul_sum_sum]
    rw [perm6]
    refine Finset.sum_congr rfl (fun r₁ hr₁ => ?_)
    refine Finset.sum_congr rfl (fun r₂ hr₂ => ?_)
    refine Finset.sum_congr rfl (fun s₂ hs₂ => ?_)
    refine Finset.sum_congr rfl (fun n₁ hn₁ => ?_)
    refine Finset.sum_congr rfl (fun n₂ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s₁ hs₁ => ?_)
    have m1 := (mem_dyadic hS.le).mp hs₁
    have m2 := (mem_dyadic hR).mp hr₁
    have m3 := (mem_dyadic hS.le).mp hs₂
    have m4 := (mem_dyadic hR).mp hr₂
    have m5 := (mem_dyadic hN).mp hn₁
    have p1 : 0 < s₁ := by exact_mod_cast hS.trans m1.1
    have p2 : 0 < r₁ := by exact_mod_cast hR.trans_lt m2.1
    have p3 : 0 < s₂ := by exact_mod_cast hS.trans m3.1
    have p4 : 0 < r₂ := by exact_mod_cast hR.trans_lt m4.1
    have p5 : 0 < n₁ := by exact_mod_cast hN.trans_lt m5.1
    have hB : ((r₂ * s₂ : ℕ) : ℝ) ≤ 4 * R * S := by
      push_cast; nlinarith [m3.2, m4.2]
    rw [term46 α c c' a 𝒩 he hf hq0 p1 p2 p3 p4 p5 hS.ne' hB hQq m1.1]
  · intro q hq hnot
    have hle : (q : ℝ) ≤ Q := by
      by_contra hlt
      push Not at hlt
      apply hnot
      unfold qSet at hq
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨?_, hq.2⟩
      rw [mem_dyadic hQ]
      refine ⟨hlt, ?_⟩
      have := (Finset.mem_Icc.mp hq.1).2
      exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by linarith))
    refine Finset.sum_eq_zero (fun r₁ _ => Finset.sum_eq_zero (fun r₂ _ =>
      Finset.sum_eq_zero (fun s₂ _ => Finset.sum_eq_zero (fun n₁ _ =>
        Finset.sum_eq_zero (fun n₂ _ => ?_)))))
    unfold w46
    rw [if_neg (fun h => absurd h.2 (not_lt.mpr hle))]
    simp

end

end Goldbach1745928.V7.Lichtman
