import Goldbach1745928.V7.Lichtman.DispersionAssemble
import Goldbach1745928.V7.Lichtman.DispersionUVAux4

/-! # Dispersion leaf `LeafV` (see DispersionWDefs.lean and notes/sinb2.md) -/

namespace Goldbach1745928.V7.Lichtman

open Finset Real MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

noncomputable section

open scoped Classical

theorem leafV_proved : LeafV := by
  refine ⟨1, one_pos, fun ε hε hε1 c₀ hc₀ A hA => ?_⟩
  have hδ : 0 < ε / 100 := by positivity
  obtain ⟨Cφ, hCφ, hφ⟩ := inv_totient_le_rpow hδ
  obtain ⟨Cτ, hCτ, hτ⟩ := card_divisors_le_rpow hδ
  obtain ⟨Cu, hCu0, hCu⟩ := progErr_exists
  obtain ⟨X₁, hX₁⟩ := eventually_mul_log_rpow_le_rpow
    ((512 * 64 ^ 3 * Cφ * Cτ * (1 + Cu)) * (8 * c₀)) (2 * A) ε hε
  refine ⟨1, max X₁ 3, by norm_num, fun x hx N M Q E F S R a hs α β γ c c' hcc => ?_⟩
  have hx3 : 3 ≤ x := le_of_max_le_right hx
  have hx1 : 1 ≤ x := by linarith
  have hL : 0 < Real.log x ^ (2 * A) := Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _
  have hQ := hs.hQ; have hE := hs.hE; have hF := hs.hF; have hS := hs.hS; have hR := hs.hR
  have hN := hs.hN; have hM := hs.hM
  have hB : 0 ≤ Cφ * (64 * x) ^ (ε / 100) / (Q * (E * F) * (S * R)) *
      (4 * N * (Cτ * (64 * x * (64 * x)) ^ (ε / 100)) +
        4 * N ^ 2 * Cu * (Cτ * (64 * x * (64 * x)) ^ (ε / 100))) := by positivity
  have h := abs_kSum_sub_le α c c' a N M Q E F S R (ΦV a)
    (fun q e f s₁ r₁ s₂ r₂ => mainT M (q * (e * f) * (s₁ * r₁)) (q * (e * f) * (s₂ * r₂)) *
      (aCop α N (q * (e * f) * (s₁ * r₁)) * aCop α N (q * (e * f) * (s₂ * r₂)))) _ hB
    hcc.hc hcc.hc' (by
      intro q hq e he f hf s₁ hs₁ r₁ hr₁ s₂ hs₂ r₂ hr₂ hne
      have hq' : q ∈ dyadic Q := (Finset.mem_filter.mp hq).1
      obtain ⟨h1, hT1, hk1⟩ := tuple_mod hx1 hε hs hδ.le hCφ hφ hq' he hf hs₁ hr₁
      obtain ⟨h2, hT2, hk2⟩ := tuple_mod hx1 hε hs hδ.le hCφ hφ hq' he hf hs₂ hr₂
      have hka : (q * (e * f) * (s₁ * r₁)).Coprime a.natAbs := by
        have hqa : q.Coprime a.natAbs := (Finset.mem_filter.mp hq).2
        have h1' := (hcc.hcs e s₁ (left_ne_zero_of_mul (left_ne_zero_of_mul hne))).2
        have h2' := (hcc.hc'r f r₁ (right_ne_zero_of_mul (left_ne_zero_of_mul hne))).2
        have he' : e.Coprime a.natAbs := Nat.Coprime.coprime_mul_right h1'
        have hs' : s₁.Coprime a.natAbs := Nat.Coprime.coprime_mul_left h1'
        have hf' : f.Coprime a.natAbs := Nat.Coprime.coprime_mul_right h2'
        have hr' : r₁.Coprime a.natAbs := Nat.Coprime.coprime_mul_left h2'
        exact Nat.Coprime.mul_left (Nat.Coprime.mul_left hqa (Nat.Coprime.mul_left he' hf'))
          (Nat.Coprime.mul_left hs' hr')
      exact tupleV hCu (by linarith) hN α hcc.hα a _ _ _ h1 h2 hka hT2
        (tau_le hδ.le hCτ hτ (Nat.pos_of_ne_zero h2) (hk2.trans (by nlinarith)))
        (tau_a_le hx1 hε1 hs hδ.le hCτ hτ))
  rw [Xmain_eq]
  refine h.trans ?_
  refine (mul_le_mul_of_nonneg_right (card_tuples_le hQ hE hF hS hR) hB).trans ?_
  exact algV hx1 hN (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) hCφ hCτ hCu0.le (by linarith) hL hδ.le (by linarith) (keyV hx1 hε hs)
    (hX₁ x (le_of_max_le_left hx))

end

end Goldbach1745928.V7.Lichtman
