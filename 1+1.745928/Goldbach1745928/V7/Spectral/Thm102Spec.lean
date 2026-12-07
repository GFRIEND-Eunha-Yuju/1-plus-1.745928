import Goldbach1745928.V7.Spectral.Thm102ABL
import Goldbach1745928.V7.Spectral.Thm102Kuz

/-!
# Spectral layer, Theorem 10.2: from `ABLFactorizationHyp` to `abl_cs` (owner: yuju)

Plan steps (d3), (d4): `‖∑' z‖` from uniform finite-sum bounds (no summability needed), and
the indicator-weight instances of `ABLFactorizationHyp.maass` / `.holo` in the shape of the
hypothesis `hABL` of `abl_cs`.
-/

noncomputable section

open Finset

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- (d3) `‖∑' z‖ ≤ B` from `∑_{j∈F} ‖z j‖ ≤ B` for all finite `F`. -/
lemma norm_tsum_le_of_finite {J : Type} (z : J → ℂ) (B : ℝ)
    (h : ∀ F : Finset J, ∑ j ∈ F, ‖z j‖ ≤ B) : ‖∑' j, z j‖ ≤ B := by
  have hs : Summable (fun j => ‖z j‖) := summable_of_sum_le (fun j => norm_nonneg _) h
  exact (norm_tsum_le_tsum_norm hs).trans (Real.tsum_le_of_sum_le (fun j => norm_nonneg _) h)

/-- ABL (Maass part) with the indicator weight of one spectral parameter; the twist `u` is
chosen before the parameter `x` (wave 10). -/
lemma abl_maass_ind {D : SpectralFamily} (hABL : ABLFactorizationHyp D) {ε : ℝ} (hε : 0 < ε) :
    ∃ Cε : ℝ, ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → Nat.Coprime r s →
    ∀ a : ℤ, a ≠ 0 → Int.gcd a ((r : ℤ) * s) = 1 → ∀ N : ℝ, 1 / 2 ≤ N → ∀ b : ℕ → ℂ,
    ∃ u : ℕ → ℕ → ℂ, TwistBounded u ∧ ∀ x : ℂ,
    (∀ n'' ∈ smoothDivisors a (2 * N), Summable (fun i => ind (D (r * s)).κ x i *
        ‖ablPieceTw a N b ((D (r * s)).ρ i (sigmaCusp r s)) (u n'') n''‖ ^ 2)) →
    Summable (fun i => ind (D (r * s)).κ x i *
        ‖ablLeft a N b ((D (r * s)).ρ i (sigmaCusp r s))‖ ^ 2) ∧
    Real.sqrt (∑' i, ind (D (r * s)).κ x i *
        ‖ablLeft a N b ((D (r * s)).ρ i (sigmaCusp r s))‖ ^ 2) ≤
      (Cε * (|(a : ℝ)| * N * r * s) ^ ε) *
        ∑ n'' ∈ smoothDivisors a (2 * N), (|(a : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
          Real.sqrt (∑' i, ind (D (r * s)).κ x i *
            ‖ablPieceTw a N b ((D (r * s)).ρ i (sigmaCusp r s)) (u n'') n''‖ ^ 2) := by
  classical
  obtain ⟨Cε, h⟩ := hABL.maass ε hε
  refine ⟨Cε, fun r s hr hs hrs a ha hg N hN b => ?_⟩
  obtain ⟨u, hu, hw⟩ := h r s hr hs hrs a ha hg N hN b
  refine ⟨u, hu, fun x hsum => ?_⟩
  have hw := hw (fun z => if z = x then 1 else 0) (fun z => by split_ifs <;> norm_num)
  have e : (fun j => (fun z : ℂ => if z = x then (1 : ℝ) else 0) ((D (r * s)).κ j)) =
      ind (D (r * s)).κ x := by
    funext j; unfold ind; rfl
  rw [e] at hw
  exact hw hsum

/-- ABL (holomorphic part) with the indicator weight of one weight `k`; the twist `u` is
chosen before `x` (wave 10). -/
lemma abl_holo_ind {D : SpectralFamily} (hABL : ABLFactorizationHyp D) {ε : ℝ} (hε : 0 < ε) :
    ∃ Cε : ℝ, ∀ r s : ℕ, 1 ≤ r → 1 ≤ s → Nat.Coprime r s →
    ∀ a : ℤ, a ≠ 0 → Int.gcd a ((r : ℤ) * s) = 1 → ∀ N : ℝ, 1 / 2 ≤ N → ∀ b : ℕ → ℂ,
    ∃ u : ℕ → ℕ → ℂ, TwistBounded u ∧ ∀ x : ℕ,
    (∀ n'' ∈ smoothDivisors a (2 * N), Summable (fun i => ind (fun p : (Σ k : ℕ,
        Fin ((D (r * s)).holoDim k)) => p.1) x i *
        ‖ablPieceTw a N b (holoF (D (r * s)) (sigmaCusp r s) i) (u n'') n''‖ ^ 2)) →
    Summable (fun i => ind (fun p : (Σ k : ℕ, Fin ((D (r * s)).holoDim k)) => p.1) x i *
        ‖ablLeft a N b (holoF (D (r * s)) (sigmaCusp r s) i)‖ ^ 2) ∧
    Real.sqrt (∑' i, ind (fun p : (Σ k : ℕ, Fin ((D (r * s)).holoDim k)) => p.1) x i *
        ‖ablLeft a N b (holoF (D (r * s)) (sigmaCusp r s) i)‖ ^ 2) ≤
      (Cε * (|(a : ℝ)| * N * r * s) ^ ε) *
        ∑ n'' ∈ smoothDivisors a (2 * N), (|(a : ℝ)| * n'') ^ ((7 / 32 : ℝ) / 2) *
          Real.sqrt (∑' i, ind (fun p : (Σ k : ℕ, Fin ((D (r * s)).holoDim k)) => p.1) x i *
            ‖ablPieceTw a N b (holoF (D (r * s)) (sigmaCusp r s) i) (u n'') n''‖ ^ 2) := by
  classical
  obtain ⟨Cε, h⟩ := hABL.holo ε hε
  refine ⟨Cε, fun r s hr hs hrs a ha hg N hN b => ?_⟩
  obtain ⟨u, hu, hw⟩ := h r s hr hs hrs a ha hg N hN b
  refine ⟨u, hu, fun x hsum => ?_⟩
  have hw := hw (fun k => if k = x then 1 else 0) (fun k => by split_ifs <;> norm_num)
  have e : (fun p : (Σ k : ℕ, Fin ((D (r * s)).holoDim k)) =>
      (fun k : ℕ => if k = x then (1 : ℝ) else 0) p.1) =
      ind (fun p : (Σ k : ℕ, Fin ((D (r * s)).holoDim k)) => p.1) x := by
    funext j; unfold ind; split_ifs <;> simp_all
  rw [e] at hw
  exact hw hsum

end Thm102S

end Goldbach1745928.V7.Spectral
