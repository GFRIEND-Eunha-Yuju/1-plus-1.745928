import Goldbach1745928.V7.Spectral.Thm102Sep

/-!
# Spectral layer, Theorem 10.2: phase algebra of the separation step (owner: yuju)

With `x = 4π√(|a|mn)/(cs√r)` and `P = Pk a r s`:
`c^{iωj} (m/(sc))^{iωk} = (√m)^{iω(j+k)} · P^{iωj}(sP)^{-iωk}(√n)^{iω(j-k)}Z^{iω(k-j)} · (x/Z)^{iω(k-j)}`
(`phase_split`).
-/

noncomputable section

open Complex

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

lemma eT_exp_form (τ y : ℝ) : eT τ y = Complex.exp (I * ((τ * Real.log y : ℝ) : ℂ)) := by
  unfold eT; congr 1; push_cast; ring

theorem phase_split (a : ℤ) (ha : a ≠ 0) {c m n r s : ℕ} (hc : 0 < c) (hm : 0 < m) (hn : 0 < n)
    (hr : 0 < r) (hs : 0 < s) (j k : ℤ) {Z : ℝ} (hZ : 0 < Z) :
    let x := 4 * Real.pi * Real.sqrt (|(a : ℝ)| * m * n) / (c * s * Real.sqrt r)
    eT (om * j) c * eT (om * k) (m / ((s : ℝ) * c)) =
      phaseM j k m *
        (eT (om * j) (Pk a r s) * eT (-(om * k)) (s * Pk a r s) *
          eT (om * (j - k)) (Real.sqrt n) * eT (om * (k - j)) Z) *
        eT (om * (k - j)) (x / Z) := by
  intro x
  have ha' : 0 < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hpi := Real.pi_pos
  have hsr : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hr'
  have hsa : 0 < Real.sqrt |(a : ℝ)| := Real.sqrt_pos.mpr ha'
  have hP : 0 < Pk a r s := by unfold Pk; positivity
  have hx : 0 < x := by positivity
  -- logarithms
  have lsq : ∀ y : ℝ, 0 < y → Real.log (Real.sqrt y) = Real.log y / 2 := fun y hy => by
    rw [Real.log_sqrt hy.le]
  have lP : Real.log (Pk a r s) = Real.log (4 * Real.pi) + Real.log |(a : ℝ)| / 2 -
      Real.log s - Real.log r / 2 := by
    unfold Pk
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hsa.ne',
      Real.log_mul hs'.ne' hsr.ne', lsq _ ha', lsq _ hr']
    ring
  have lx : Real.log x = Real.log (4 * Real.pi) + Real.log |(a : ℝ)| / 2 + Real.log m / 2 +
      Real.log n / 2 - Real.log c - Real.log s - Real.log r / 2 := by
    show Real.log (4 * Real.pi * Real.sqrt (|(a : ℝ)| * m * n) / (c * s * Real.sqrt r)) = _
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
      Real.log_mul (by positivity) hn'.ne', Real.log_mul ha'.ne' hm'.ne',
      Real.log_mul (by positivity) hsr.ne', Real.log_mul hc'.ne' hs'.ne', lsq _ hr']
    ring
  have lξ : Real.log (m / ((s : ℝ) * c)) = Real.log m - Real.log s - Real.log c := by
    rw [Real.log_div hm'.ne' (by positivity), Real.log_mul hs'.ne' hc'.ne']; ring
  have lsP : Real.log (s * Pk a r s) = Real.log s + Real.log (Pk a r s) :=
    Real.log_mul hs'.ne' hP.ne'
  have lxZ : Real.log (x / Z) = Real.log x - Real.log Z := Real.log_div hx.ne' hZ.ne'
  simp only [phaseM, eT_exp_form, ← Complex.exp_add]
  congr 1
  rw [lsq _ hm', lsq _ hn', lsP, lxZ, lx, lξ, lP]
  push_cast
  ring

end Thm102S

end Goldbach1745928.V7.Spectral
