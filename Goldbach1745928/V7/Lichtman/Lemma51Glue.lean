import Goldbach1745928.V7.Lichtman.Lemma51Consts

/-!
# Lemma 5.1: gluing `pieces_le`, `Phi_bound` and `core_from_Phi`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real Goldbach1745928.V7.Spectral

noncomputable section

theorem TPhi_le {u T A1 E G c₀ Xe Cst xε nsd A2 Zr : ℝ} (hu : 1 ≤ u)
    (hT0 : 0 ≤ T) (hT : T ≤ A1 * u ^ 3) (hE0 : 0 ≤ E) (hE : E ≤ u ^ 10) (hG0 : 0 ≤ G)
    (hG : G * u ^ 7000 ≤ c₀) (hc₀ : 0 ≤ c₀) (hXe0 : 0 ≤ Xe) (hXe : Xe ≤ 455 * u ^ 16)
    (hCst : 0 ≤ Cst) (hxε0 : 0 ≤ xε) (hxε : xε ≤ u ^ 1000) (hn0 : 0 ≤ nsd)
    (hn : nsd ≤ A2 * u ^ 4) (hZr0 : 0 ≤ Zr) (hZr : Zr * u ^ 14000 ≤ 1) :
    T ^ 3 * PhiDef T E G Cst Xe c₀ xε nsd Zr * u ^ 6450 ≤ A3c A1 A2 c₀ Cst := by
  have h := Phi_bound (K₂ := K2c c₀) hu hT0 hT hE0 hE hG0 hG hc₀ hXe0 hXe hCst
    (by unfold K2c; positivity) hxε0 hxε hn0 hn hZr0 hZr
  have hu0 : 0 < u := by linarith
  have e : T ^ 3 * PhiDef T E G Cst Xe c₀ xε nsd Zr * u ^ 7000 =
      T ^ 3 * PhiDef T E G Cst Xe c₀ xε nsd Zr * u ^ 6450 * u ^ 550 := by ring
  unfold A3c
  unfold PhiDef at e
  rw [e] at h
  unfold PhiDef
  exact le_of_mul_le_mul_right h (by positivity)

theorem PhiDef_nonneg {T E G Cst Xe c₀ xε nsd Zr : ℝ} (hT : 0 ≤ T) (hE : 0 ≤ E) (hG : 0 ≤ G)
    (hC : 0 ≤ Cst) (hX : 0 ≤ Xe) : 0 ≤ PhiDef T E G Cst Xe c₀ xε nsd Zr := by
  unfold PhiDef; positivity

/-- **All analytic input assembled.** -/
theorem final_step {K0 εT ε0 : ℝ} (hK0 : 0 ≤ K0) (hεT : 0 ≤ εT) (hε01 : 0 < ε0)
    (hε1 : ε0 ≤ 1) {Cst : ℝ} (hCst : 0 ≤ Cst)
    (h18 : ∀ C D N R S : ℝ, 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S →
      ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b →
      ∀ g : (Fin 5 → ℝ) → ℂ, Thm18Weight C D ε0 lB g → IsProdWeight g →
      ∀ a : ℤ, a ≠ 0 → QuintCoprime a b →
        ‖quintSum a 1 0 0 C D N R S b g‖ ≤
          Cst * (|(a : ℝ)| * (1 : ℕ) * C * D * N * R * S) ^ (εT + K0 * ε0) *
            ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b))
    {a : ℤ} (ha : a ≠ 0) {d : ℕ} (hd : 1 ≤ d) (𝒩 : Set (ℕ × ℕ))
    {N M Q Q' R S H B₁ B₂ Cl x T L E c₀ ε Z₂ Xmax u A1 A2 Kl : ℝ}
    (hN : 1 ≤ N) (hR : 1 / 2 ≤ R) (hNR : 1 ≤ N * R) (hS : 1 ≤ S) (hM : 0 < M) (hQ : 1 / 2 ≤ Q) (hQN : Q ≤ N)
    (hQ' : Q' ≤ 2 * Q) (hx : 1 < x) (hε : 0 ≤ ε) (hc₀ : 0 ≤ c₀) (hE : 1 ≤ E)
    (hH0 : 0 ≤ H) (hHS : H ≤ S) (hH : H ≤ E * (Q * R ^ 2 * S ^ 2 / M))
    (hY1 : 1 ≤ N / Q * (4 * H * S)) (hY5 : N / Q * (4 * H * S) ≤ 5 * S ^ 2)
    (hT0 : 0 ≤ T) (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hLz : 4 * S ^ 2 ≤ L) (hL : 4 * H * S ≤ L) (hYL : 2 * (N / Q * (4 * H * S)) ≤ L)
    (hL8 : 8 * (N * R * S) ≤ L)
    (hA : |(a : ℝ)| ≤ x * x ^ ε) (hxNM : x ≤ c₀ * (N * M))
    (hZ : (|(a : ℝ)| ^ ((7 : ℝ) / 32) + (N * R / S) ^ (2 * ((7 : ℝ) / 32))) *
      (N * R ^ 2 * S ^ 5 * Q) ≤ 2 * Z₂)
    (hX : ∀ Tb Tc : ℝ, 0 ≤ Tb → 0 ≤ Tc → Tb ≤ 8 * (N * R) → Tc ≤ 16 * (N * R * S) →
      |(a : ℝ)| * (4 / 5 * Tc) * (4 / 5 * Tb) * (N / Q * (4 * H * S)) * S ^ 2 ≤ Xmax)
    (hu : 1 ≤ u) (hTu : T ≤ A1 * u ^ 3) (hEu : E ≤ u ^ 10)
    (hGu : N * R ^ 2 * S / M * u ^ 7000 ≤ c₀) (hXe : Xmax ^ (εT + K0 * ε0) ≤ 455 * u ^ 16)
    (hxε : x ^ ε ≤ u ^ 1000)
    (hn : ((smoothDivisors a (2 * (N / Q * (4 * H * S)))).card : ℝ) ≤ A2 * u ^ 4)
    (hZr : Z₂ / x ^ 2 * u ^ 14000 ≤ 1)
    (hlog : 3 + 2 * Real.log ((⌊2 * S⌋₊ + 1 : ℕ) : ℝ) ≤ Kl * u) :
    (∀ α γ lam : ℕ → ℂ, (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖γ n‖ ≤ 1) → (∀ n, ‖lam n‖ ≤ 1) →
      ‖lemma51W α γ lam a d N Q Q' R S H B₁ B₂ Cl x 𝒩‖ * u ^ 1000 ≤
        Kl * Real.sqrt (3072 * A3c A1 A2 c₀ Cst) * (N ^ 2 / Q)) ∧
    (∀ (w : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → ℂ) (l : ℕ → ℂ) (η : ℤ → ℂ),
      (∀ o ∈ oBox a N Q Q' R S, ‖w o‖ ≤ 1 / (R ^ 2 * S ^ 2 * Q)) →
      (∀ o, w o ≠ 0 → outerO a d N B₂ Cl x 𝒩 o) → (∀ s, ‖l s‖ ≤ 1) → (∀ h, ‖η h‖ ≤ 1) →
      ‖lemma51Outer w l η a d N Q Q' R S H‖ * u ^ 1000 ≤
        Real.sqrt (3072 * A3c A1 A2 c₀ Cst) * (N ^ 2 / Q)) := by
  have hQ0 : 0 < Q := by linarith
  have hXm : 0 ≤ Xmax := le_trans (by positivity) (hX 0 0 le_rfl le_rfl (by positivity)
    (by positivity))
  have hXe0 : 0 ≤ Xmax ^ (εT + K0 * ε0) := Real.rpow_nonneg hXm _
  have hG0 : 0 ≤ N * R ^ 2 * S / M := by positivity
  have hZ0 : 0 ≤ Z₂ := by
    have : 0 ≤ (|(a : ℝ)| ^ ((7 : ℝ) / 32) + (N * R / S) ^ (2 * ((7 : ℝ) / 32))) *
      (N * R ^ 2 * S ^ 5 * Q) := by positivity
    linarith
  have hpiece := fun (l : ℕ → ℂ) (η : ℤ → ℂ) (hl : ∀ s, ‖l s‖ ≤ 1) (hη : ∀ h, ‖η h‖ ≤ 1)
      (i : ℕ) (hi : i < 4) (j : ℕ) (hj : j < 6) =>
    pieces_le hK0 hεT hε01 hε1 hCst h18 ha hN hR hNR hS hM hQ0 hx.le hε hc₀
      hE hH0 hHS hH hY1 hY5 hT0 hT hLz hL hYL hA hxNM hZ hX l hl η hη i hi j hj
  have hTΦ := TPhi_le hu hT0 hTu (by linarith) hEu hG0 hGu hc₀ hXe0 hXe hCst (by positivity) hxε
      (by positivity) hn (by positivity) hZr
  refine ⟨fun α γ lam hα hγ hlam => ?_, fun w l η hw hsupp hl hη => ?_⟩
  · exact core_from_Phi α γ lam hα hγ hlam a hd (𝒩 := 𝒩) (B₁ := B₁) (B₂ := B₂) (Cl := Cl)
      (Q' := Q') (H := H) hN hR hNR hS hQ hQN hQ' hx hT0 hT hL8
      (PhiDef_nonneg hT0 (by linarith) hG0 hCst hXe0) hpiece hu hTΦ hlog
  · exact outer_from_Phi w l η hl hη a hd (𝒩 := 𝒩) (B₂ := B₂) (Cl := Cl) (Q' := Q') (H := H)
      hN hR hNR hS hQ hQN hQ' hx hT0 hT hL8 hw hsupp hpiece hu hTΦ

end

end Goldbach1745928.V7.Lichtman
