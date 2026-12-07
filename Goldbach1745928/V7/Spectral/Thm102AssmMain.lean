import Goldbach1745928.V7.Spectral.Thm102AssmJK
import Goldbach1745928.V7.Spectral.Thm102SepMain

/-!
# Lichtman Theorem 10.2 from the spectral hypotheses and the strong large sieve (owner: yuju)

`quintDual_sep` writes `quintDual` as `∑_{(j,k)} α_j β_k I(j,k)`; `jk_bound` bounds `I(j,k)`
by `K (1+|j|)³(1+|k|)³ (2X)^ε √G2`, and `asG2_eq` identifies `√G2 = (1/(CS)) √(L₁² M)`.
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral
namespace Thm102S

/-- Norm bound from a `HasSum` over `ℤ × ℤ` with separated majorants. -/
lemma norm_le_of_hasSum_sep {f : ℤ × ℤ → ℂ} {q : ℂ} (hf : HasSum f q) {u v : ℤ → ℝ} {A : ℝ}
    (_hA : 0 ≤ A) (hu0 : ∀ j, 0 ≤ u j) (hv0 : ∀ k, 0 ≤ v k) (hu : Summable u) (hv : Summable v)
    (hb : ∀ p, ‖f p‖ ≤ A * (u p.1 * v p.2)) :
    ‖q‖ ≤ A * ((∑' j, u j) * ∑' k, v k) := by
  have hg : Summable (fun p : ℤ × ℤ => u p.1 * v p.2) :=
    hu.mul_of_nonneg hv (fun j => hu0 j) (fun k => hv0 k)
  have hgA : Summable (fun p : ℤ × ℤ => A * (u p.1 * v p.2)) := hg.mul_left A
  have hfn : Summable (fun p => ‖f p‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hgA
  rw [← hf.tsum_eq, hu.tsum_mul_tsum hv hg, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hfn).trans (Summable.tsum_le_tsum hb hfn hgA)

end Thm102S

/-- **Lichtman Theorem 10.2** from Kuznetsov, Kim–Sarnak, ABL and the strong spectral large
sieve (DI Theorem 2). -/
theorem lichtmanThm102_of_LS {D : SpectralFamily} (hK : KuznetsovHyp D) (hKS : KimSarnakHyp D)
    (hABL : ABLFactorizationHyp D) (hLS : SpectralLargeSieve D) : LichtmanThm102 := by
  obtain ⟨Ku, hKu0, hsep⟩ := Thm102S.quintDual_sep
  refine ⟨15, by norm_num, fun ε hε ε0 hε0 B => ?_⟩
  obtain ⟨Kj, hKj0, hjk⟩ := Thm102S.jk_bound hK hKS hABL hLS hε
  set SB : ℝ := ∑ p ∈ range 6, B (Pi.single 0 p)
  refine ⟨Kj * (Ku * |SB| * 32) * (Ku * 32) * 2 ^ ε, ?_⟩
  intro C D N R S hC hD hN hR hS hε01 b hb hbd g hg hgp a ha hab sgn hsgn M hM hMle
  have hctx : Thm102S.AsCtx a C D N R S ε0 M :=
    ⟨ha, hC, hD, hN, hR, hS, hε0, hε01, hM, hMle⟩
  obtain ⟨ha1, hC0, hS0, hR0, hN0, hM0, hX⟩ := Thm102S.asCtx_basic hctx
  obtain ⟨α, β, w, hw, hαs, hαb, hβs, hβb, hsum⟩ :=
    hsep C D N R S ε0 B hC hD hN hR hS hε0 hε01 b hb hbd g hg hgp a ha sgn hsgn M hM hMle
  set X : ℝ := |(a : ℝ)| * C * D * N * R * S with hXdef
  have hXa : Thm102S.asX a C D N R S = X := rfl
  have hX0 : 0 < X := by positivity
  set Gs : ℝ := Real.sqrt (Thm102S.asG2 a C M N R S b)
  have hGs : Gs = 1 / (C * S) * Real.sqrt (lichtmanL1sq a C M N R S b * M) := by
    simp only [Gs]
    rw [← Thm102S.asG2_eq_proved a hC0 hM0 hN0 hR0 hS0 b, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  have hq := Thm102S.norm_le_of_hasSum_sep hsum
    (A := Kj * ((2 * X) ^ ε * Gs)) (by positivity)
    (fun j => by positivity) (fun k => by positivity) hαs hβs (fun p => by
      rw [norm_mul, norm_mul]
      have := hjk a C D N R S ε0 M hctx b hb hab w hw sgn hsgn p.1 p.2
      rw [hXa] at this
      calc ‖α p.1‖ * ‖β p.2‖ * ‖_‖ ≤ ‖α p.1‖ * ‖β p.2‖ *
            (Kj * ((1 + |(p.1 : ℝ)|) ^ 3 * (1 + |(p.2 : ℝ)|) ^ 3) * ((2 * X) ^ ε * Gs)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by ring)
  refine hq.trans ?_
  have hC2X : 2 * C ≤ 4 * X := by
    have : C * 1 ≤ C * (|(a : ℝ)| * D * N * R * (2 * S)) := by
      apply mul_le_mul_of_nonneg_left _ hC0.le
      have h1 : 1 ≤ |(a : ℝ)| * D := one_le_mul_of_one_le_of_one_le ha1 hD
      have h2 : 1 ≤ |(a : ℝ)| * D * N := one_le_mul_of_one_le_of_one_le h1 hN
      have h3 : 1 ≤ |(a : ℝ)| * D * N * R := one_le_mul_of_one_le_of_one_le h2 hR
      exact one_le_mul_of_one_le_of_one_le h3 (by linarith)
    have : C * (|(a : ℝ)| * D * N * R * (2 * S)) = 2 * X := by rw [hXdef]; ring
    linarith
  have hu : ∑' j : ℤ, ‖α j‖ * (1 + |(j : ℝ)|) ^ 3 ≤ Ku * |SB| * 32 * X ^ (5 * ε0) := by
    refine hαb.trans ?_
    have h1 : (2 * C) ^ (5 * ε0) ≤ (4 * X) ^ (5 * ε0) :=
      Real.rpow_le_rpow (by positivity) hC2X (by positivity)
    have h2 : (4 : ℝ) ^ (5 * ε0) ≤ 32 := by
      calc (4 : ℝ) ^ (5 * ε0) ≤ 4 ^ ((5 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 32 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
          norm_num
    rw [Real.mul_rpow (by norm_num) hX0.le] at h1
    have hSB : SB ≤ |SB| := le_abs_self _
    have hpos : 0 ≤ (2 * C) ^ (5 * ε0) := by positivity
    calc Ku * SB * (2 * C) ^ (5 * ε0) ≤ Ku * |SB| * (2 * C) ^ (5 * ε0) := by gcongr
      _ ≤ Ku * |SB| * (32 * X ^ (5 * ε0)) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      _ = _ := by ring
  have hv : ∑' k : ℤ, ‖β k‖ * (1 + |(k : ℝ)|) ^ 3 ≤ Ku * 32 * D * X ^ (10 * ε0) := by
    refine hβb.trans ?_
    have h2 : (2 : ℝ) ^ (10 * ε0) ≤ 32 := by
      calc (2 : ℝ) ^ (10 * ε0) ≤ 2 ^ (5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 32 := by norm_num
    rw [Real.mul_rpow (by norm_num) hX0.le]
    calc Ku * D * (2 ^ (10 * ε0) * X ^ (10 * ε0)) ≤ Ku * D * (32 * X ^ (10 * ε0)) := by gcongr
      _ = _ := by ring
  have hu0 : 0 ≤ ∑' j : ℤ, ‖α j‖ * (1 + |(j : ℝ)|) ^ 3 := tsum_nonneg fun _ => by positivity
  have hv0 : 0 ≤ ∑' k : ℤ, ‖β k‖ * (1 + |(k : ℝ)|) ^ 3 := tsum_nonneg fun _ => by positivity
  have hGs0 : 0 ≤ Gs := Real.sqrt_nonneg _
  have hexp : X ^ (ε + 15 * ε0) = X ^ ε * X ^ (5 * ε0) * X ^ (10 * ε0) := by
    rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; ring_nf
  calc Kj * ((2 * X) ^ ε * Gs) * ((∑' j : ℤ, ‖α j‖ * (1 + |(j : ℝ)|) ^ 3) *
        ∑' k : ℤ, ‖β k‖ * (1 + |(k : ℝ)|) ^ 3)
      ≤ Kj * ((2 * X) ^ ε * Gs) * ((Ku * |SB| * 32 * X ^ (5 * ε0)) *
          (Ku * 32 * D * X ^ (10 * ε0))) := by gcongr
    _ = Kj * (Ku * |SB| * 32) * (Ku * 32) * 2 ^ ε * X ^ (ε + 15 * ε0) * (D * Gs) := by
        rw [Real.mul_rpow (by norm_num) hX0.le, hexp]; ring
    _ = _ := by rw [hGs]; ring

end Goldbach1745928.V7.Spectral
