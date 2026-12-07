import Goldbach1745928.V7.Lichtman.DispersionExpand

/-!
# `DispBoundX` from the five leaves `LeafU, LeafV, LeafWbad, LeafWgood, LeafWmain`

`dispSumX = (W_good - Ymain) + W_bad + (Ymain - Xmain) - 2 (V - Xmain) + (U - Xmain)`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

theorem dispBoundX_of_leaves (hU : LeafU) (hV : LeafV) (hWb : LeafWbad) (hWg : LeafWgood)
    (hWm : LeafWmain) : DispBoundX := by
  obtain ⟨e1, he1, HU⟩ := hU
  obtain ⟨e2, he2, HV⟩ := hV
  obtain ⟨e3, he3, HWb⟩ := hWb
  obtain ⟨e4, he4, HWg⟩ := hWg
  obtain ⟨e5, he5, HWm⟩ := hWm
  refine ⟨min (min e1 e2) (min e3 (min e4 e5)),
    lt_min (lt_min he1 he2) (lt_min he3 (lt_min he4 he5)), ?_⟩
  intro ε hε hεlt c₀ hc₀ B K A hA
  have l1 : ε < e1 := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : ε < e2 := lt_of_lt_of_le hεlt ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : ε < e3 := lt_of_lt_of_le hεlt ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : ε < e4 := lt_of_lt_of_le hεlt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have l5 : ε < e5 := lt_of_lt_of_le hεlt
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Cu, Xu, hCu, HU'⟩ := HU ε hε l1 c₀ hc₀ A hA
  obtain ⟨Cv, Xv, hCv, HV'⟩ := HV ε hε l2 c₀ hc₀ A hA
  obtain ⟨Cl₀, HWb'⟩ := HWb ε hε l3 c₀ hc₀ A hA
  set Cl : ℝ := max Cl₀ (2 * A + 1) with hCl
  obtain ⟨Cb, Xb, hCb, HWb''⟩ := HWb' Cl (le_max_left _ _)
  obtain ⟨Cg, Xg, hCg, HWg'⟩ := HWg ε hε l4 c₀ hc₀ A hA Cl
  obtain ⟨Cm, Xm, hCm, HWm'⟩ := HWm ε hε l5 c₀ hc₀ B K A hA Cl (le_max_right _ _)
  refine ⟨Cg + Cb + Cm + 2 * Cv + Cu, 1, max (max (max Xu Xv) (max Xb Xg)) (max Xm 3),
    by positivity, zero_le_one, ?_⟩
  intro x hx
  have hxu : Xu ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_max_left _ _)) hx
  have hxv : Xv ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
    (le_max_left _ _)) hx
  have hxb : Xb ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_left _ _)) hx
  have hxg : Xg ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_left _ _)) hx
  have hxm : Xm ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx3 : 3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  refine ⟨Cl, ?_⟩
  intro N M Q E F S R a hs α β γ c c' hcf hsw
  have hM : 0 ≤ M := by linarith [hs.hM]
  have hL1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]; have := Real.exp_one_lt_d9; linarith
  have hLK : Real.log x ≤ Real.log x ^ (1 : ℝ) := by rw [Real.rpow_one]
  set D := x ^ 2 / (Q * E * F * M * Real.log x ^ (2 * A)) with hD
  have k1 := HU' x hxu N M Q E F S R a hs α β γ c c' hcf
  have k2 := HV' x hxv N M Q E F S R a hs α β γ c c' hcf
  have k3 := HWb'' x hxb N M Q E F S R a hs α β γ c c' hcf
  have k4 := HWg' x hxg N M Q E F S R a hs α β γ c c' hcf
  have k5 := HWm' x hxm N M Q E F S R a hs α β γ c c' hcf hsw
  set e1n := ‖dispE1 α c c' a N M Q E F S R (dispH1 ε x M Q E F S R)‖
  set e2n := ‖dispE2 α c c' a N M Q E F S R (dispH2 ε x M Q E F S R) Cl x‖
  have he1n : 0 ≤ e1n := norm_nonneg _
  have he2n : 0 ≤ e2n := norm_nonneg _
  have hdiv : ∀ C' : ℝ, C' * x ^ 2 / (Q * E * F * M * Real.log x ^ (2 * A)) = C' * D := by
    intro C'; rw [hD]; ring
  rw [hdiv] at k1 k2 k3 k4 k5
  rw [dispSumX_eq, kSum_V'_eq, kSum_W_split (Cl := Cl) (x := x)]
  set WG := kSum α c c' a N M Q E F S R (ΦWG a N Cl x)
  set WB := kSum α c c' a N M Q E F S R (ΦWB a N Cl x)
  set V := kSum α c c' a N M Q E F S R (ΦV a)
  set U := kSum α c c' a N M Q E F S R (ΦU a)
  set Y := Ymain α c c' a N M Q E F S R Cl x
  set X := Xmain α c c' a N M Q E F S R
  have hE2 : M * e2n ≤ 1 * M * Real.log x ^ (1 : ℝ) * (e1n + e2n) := by
    rw [Real.rpow_one]
    have : M * e2n ≤ M * (e1n + e2n) := mul_le_mul_of_nonneg_left (by linarith) hM
    have h2 : M * (e1n + e2n) ≤ M * (e1n + e2n) * Real.log x :=
      le_mul_of_one_le_right (by positivity) hL1
    linarith
  have e : WG + WB - V - V + U = (WG - Y) + WB + (Y - X) - 2 * (V - X) + (U - X) := by ring
  rw [e, hdiv]
  have a1 := (abs_le.mp k1).2
  have a2 := (abs_le.mp k2).1
  have a3 := (abs_le.mp k3).2
  have a4 := (abs_le.mp k4).2
  have a5 := (abs_le.mp k5).2
  nlinarith

end

end Goldbach1745928.V7.Lichtman
