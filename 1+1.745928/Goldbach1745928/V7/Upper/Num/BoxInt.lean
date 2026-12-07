import Goldbach1745928.V7.Upper.Num.Aff
import Goldbach1745928.V7.Upper.Num.Log

/-! # Exact integrals of the cell minorants over open boxes

`∫_{cell} [K + (g₀ + g₁ t₀ + g₂ t₁ + g₃ t₂)/t₃] / (t₀ t₁ t₂ t₃²)` in closed form
(logarithms of the side ratios and powers of the `t₃`-endpoints). -/

namespace Goldbach1745928.V7.Upper.Num

open Set MeasureTheory Finset

namespace Bx

def loR (b : Bx) : Fin 4 → ℝ := ![b.l0, b.l1, b.l2, b.l3]
def hiR (b : Bx) : Fin 4 → ℝ := ![b.h0, b.h1, b.h2, b.h3]

/-- The open cell. -/
def cell (b : Bx) : Set (Fin 4 → ℝ) := Set.univ.pi fun i => Ioo (b.loR i) (b.hiR i)

theorem mem_of_cell {b : Bx} {t : Fin 4 → ℝ} (ht : t ∈ b.cell) : b.Mem t := by
  have h0 := ht 0 trivial; have h1 := ht 1 trivial; have h2 := ht 2 trivial
  have h3 := ht 3 trivial
  simp only [loR, hiR, Set.mem_Ioo] at h0 h1 h2 h3
  exact ⟨h0.1.le, h0.2.le, h1.1.le, h1.2.le, h2.1.le, h2.2.le, h3.1.le, h3.2.le⟩

theorem cell_measurable (b : Bx) : MeasurableSet b.cell :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

end Bx

theorem setIntegral_pi_prod (lo hi : Fin 4 → ℝ) (f : Fin 4 → ℝ → ℝ) :
    ∫ t in Set.univ.pi (fun i => Ioo (lo i) (hi i)), ∏ i, f i (t i) =
      ∏ i, ∫ x in Ioo (lo i) (hi i), f i x := by
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

theorem integrableOn_pi_prod {lo hi : Fin 4 → ℝ} {f : Fin 4 → ℝ → ℝ}
    (hf : ∀ i, IntegrableOn (f i) (Ioo (lo i) (hi i))) :
    IntegrableOn (fun t : Fin 4 → ℝ => ∏ i, f i (t i)) (Set.univ.pi fun i => Ioo (lo i) (hi i)) := by
  unfold IntegrableOn
  rw [volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (f := f) hf

/-- One-variable integrals. -/
theorem integral_Ioo_zpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {n : ℤ} (hn : n ≠ -1) :
    ∫ x in Ioo a b, x ^ n = (b ^ (n + 1) - a ^ (n + 1)) / (n + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_zpow (Or.inr ⟨hn, by
      rw [Set.uIcc_of_le hab]; exact fun h => absurd h.1 (not_le.mpr ha)⟩)]

theorem integral_Ioo_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ x in Ioo a b, x⁻¹ = Real.log (b / a) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha (ha.trans_le hab)]

theorem integral_Ioo_one {a b : ℝ} (hab : a ≤ b) : ∫ _x in Ioo a b, (1 : ℝ) = b - a := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]; simp

theorem integrableOn_Ioo_zpow {a b : ℝ} (ha : 0 < a) (n : ℤ) :
    IntegrableOn (fun x : ℝ => x ^ n) (Ioo a b) := by
  refine (ContinuousOn.integrableOn_Icc ?_).mono_set Ioo_subset_Icc_self
  exact fun x hx => (continuousAt_zpow₀ x n (Or.inl (ha.trans_le hx.1).ne')).continuousWithinAt

section Prod4

variable (f0 f1 f2 f3 : ℝ → ℝ)

/-- A product of one-variable functions. -/
def prod4 (t : Fin 4 → ℝ) : ℝ := f0 (t 0) * f1 (t 1) * f2 (t 2) * f3 (t 3)

theorem prod4_eq (t : Fin 4 → ℝ) : prod4 f0 f1 f2 f3 t = ∏ i, (![f0, f1, f2, f3] i) (t i) := by
  simp [prod4, Fin.prod_univ_four]

theorem setIntegral_prod4 (b : Bx) :
    ∫ t in b.cell, prod4 f0 f1 f2 f3 t =
      (∫ x in Ioo (b.l0 : ℝ) b.h0, f0 x) * (∫ x in Ioo (b.l1 : ℝ) b.h1, f1 x) *
        (∫ x in Ioo (b.l2 : ℝ) b.h2, f2 x) * (∫ x in Ioo (b.l3 : ℝ) b.h3, f3 x) := by
  simp_rw [prod4_eq]
  rw [Bx.cell, setIntegral_pi_prod]
  simp [Fin.prod_univ_four, Bx.loR, Bx.hiR]

variable {f0 f1 f2 f3}

theorem integrableOn_prod4 {b : Bx} (h0 : IntegrableOn f0 (Ioo (b.l0 : ℝ) b.h0))
    (h1 : IntegrableOn f1 (Ioo (b.l1 : ℝ) b.h1)) (h2 : IntegrableOn f2 (Ioo (b.l2 : ℝ) b.h2))
    (h3 : IntegrableOn f3 (Ioo (b.l3 : ℝ) b.h3)) :
    IntegrableOn (prod4 f0 f1 f2 f3) b.cell := by
  have : prod4 f0 f1 f2 f3 = fun t => ∏ i, (![f0, f1, f2, f3] i) (t i) := funext (prod4_eq _ _ _ _)
  rw [this, Bx.cell]
  refine integrableOn_pi_prod fun i => ?_
  fin_cases i <;> simpa [Bx.loR, Bx.hiR]

end Prod4

/-- The cell minorant `[K + (g₀ + g₁ t₀ + g₂ t₁ + g₃ t₂)/t₃] / (t₀ t₁ t₂ t₃²)`. -/
noncomputable def psiG (K g0 g1 g2 g3 : ℝ) (t : Fin 4 → ℝ) : ℝ :=
  (K + (g0 + g1 * t 0 + g2 * t 1 + g3 * t 2) / t 3) / (t 0 * t 1 * t 2 * t 3 ^ 2)

/-- `Bx.Pos`: positive lower corner and nondegenerate sides. -/
def Bx.Pos (b : Bx) : Prop :=
  0 < b.l0 ∧ 0 < b.l1 ∧ 0 < b.l2 ∧ 0 < b.l3 ∧ b.l0 ≤ b.h0 ∧ b.l1 ≤ b.h1 ∧ b.l2 ≤ b.h2 ∧ b.l3 ≤ b.h3

theorem setIntegral_psiG {b : Bx} (hb : b.Pos) (K g0 g1 g2 g3 : ℝ) :
    ∫ t in b.cell, psiG K g0 g1 g2 g3 t =
      let L0 := Real.log ((b.h0 : ℝ) / b.l0)
      let L1 := Real.log ((b.h1 : ℝ) / b.l1)
      let L2 := Real.log ((b.h2 : ℝ) / b.l2)
      let J2 := (1 / (b.l3 : ℝ) - 1 / b.h3)
      let J3 := (1 / (b.l3 : ℝ) ^ 2 - 1 / (b.h3 : ℝ) ^ 2) / 2
      K * L0 * L1 * L2 * J2 + J3 * (g0 * L0 * L1 * L2 + g1 * (b.h0 - b.l0) * L1 * L2 +
        g2 * L0 * (b.h1 - b.l1) * L2 + g3 * L0 * L1 * (b.h2 - b.l2)) := by
  obtain ⟨p0, p1, p2, p3, q0, q1, q2, q3⟩ := hb
  have r0 : (0 : ℝ) < b.l0 := by exact_mod_cast p0
  have r1 : (0 : ℝ) < b.l1 := by exact_mod_cast p1
  have r2 : (0 : ℝ) < b.l2 := by exact_mod_cast p2
  have r3 : (0 : ℝ) < b.l3 := by exact_mod_cast p3
  have s0 : (b.l0 : ℝ) ≤ b.h0 := by exact_mod_cast q0
  have s1 : (b.l1 : ℝ) ≤ b.h1 := by exact_mod_cast q1
  have s2 : (b.l2 : ℝ) ≤ b.h2 := by exact_mod_cast q2
  have s3 : (b.l3 : ℝ) ≤ b.h3 := by exact_mod_cast q3
  let iv : ℝ → ℝ := fun x => x ^ (-1 : ℤ)
  let i2 : ℝ → ℝ := fun x => x ^ (-2 : ℤ)
  let i3 : ℝ → ℝ := fun x => x ^ (-3 : ℤ)
  let one : ℝ → ℝ := fun x => x ^ (0 : ℤ)
  have hpt : EqOn (psiG K g0 g1 g2 g3) (fun t => K * prod4 iv iv iv i2 t +
      (g0 * prod4 iv iv iv i3 t + g1 * prod4 one iv iv i3 t + g2 * prod4 iv one iv i3 t +
        g3 * prod4 iv iv one i3 t)) b.cell := by
    intro t ht
    obtain ⟨a0, -, a1, -, a2, -, a3, -⟩ := Bx.mem_of_cell ht
    have t0 : 0 < t 0 := r0.trans_le a0
    have t1 : 0 < t 1 := r1.trans_le a1
    have t2 : 0 < t 2 := r2.trans_le a2
    have t3 : 0 < t 3 := r3.trans_le a3
    simp only [psiG, prod4, iv, i2, i3, one, zpow_neg, zpow_ofNat]
    field_simp
  have I : ∀ (a : ℝ) (f0 f1 f2 f3 : ℝ → ℝ), IntegrableOn f0 (Ioo (b.l0 : ℝ) b.h0) →
      IntegrableOn f1 (Ioo (b.l1 : ℝ) b.h1) → IntegrableOn f2 (Ioo (b.l2 : ℝ) b.h2) →
      IntegrableOn f3 (Ioo (b.l3 : ℝ) b.h3) →
      IntegrableOn (fun t => a * prod4 f0 f1 f2 f3 t) b.cell := fun a _ _ _ _ h0 h1 h2 h3 =>
    (integrableOn_prod4 h0 h1 h2 h3).const_mul a
  have z : ∀ {a c : ℝ}, 0 < a → ∀ n : ℤ, IntegrableOn (fun x : ℝ => x ^ n) (Ioo a c) :=
    fun ha n => integrableOn_Ioo_zpow ha n
  have A1 := I K iv iv iv i2 (z r0 _) (z r1 _) (z r2 _) (z r3 _)
  have A2 := I g0 iv iv iv i3 (z r0 _) (z r1 _) (z r2 _) (z r3 _)
  have A3 := I g1 one iv iv i3 (z r0 _) (z r1 _) (z r2 _) (z r3 _)
  have A4' := I g2 iv one iv i3 (z r0 _) (z r1 _) (z r2 _) (z r3 _)
  have A5 := I g3 iv iv one i3 (z r0 _) (z r1 _) (z r2 _) (z r3 _)
  have B2 : IntegrableOn (fun t => g0 * prod4 iv iv iv i3 t + g1 * prod4 one iv iv i3 t) b.cell :=
    A2.add A3
  have B3 : IntegrableOn (fun t => g0 * prod4 iv iv iv i3 t + g1 * prod4 one iv iv i3 t +
    g2 * prod4 iv one iv i3 t) b.cell := B2.add A4'
  have B4 : IntegrableOn (fun t => g0 * prod4 iv iv iv i3 t + g1 * prod4 one iv iv i3 t +
    g2 * prod4 iv one iv i3 t + g3 * prod4 iv iv one i3 t) b.cell := B3.add A5
  rw [setIntegral_congr_fun (Bx.cell_measurable b) hpt, integral_add A1 B4,
    integral_add B3 A5, integral_add B2 A4', integral_add A2 A3]
  simp only [integral_const_mul, setIntegral_prod4]
  have e1 : ∀ {a c : ℝ}, 0 < a → a ≤ c → ∫ x in Ioo a c, iv x = Real.log (c / a) := by
    intro a c ha hac; simp only [iv, zpow_neg, zpow_one]; exact integral_Ioo_inv ha hac
  have e0 : ∀ {a c : ℝ}, a ≤ c → ∫ x in Ioo a c, one x = c - a := by
    intro a c hac; simp only [one, zpow_zero]; exact integral_Ioo_one hac
  have e2 : ∫ x in Ioo (b.l3 : ℝ) b.h3, i2 x = 1 / (b.l3 : ℝ) - 1 / b.h3 := by
    simp only [i2]; rw [integral_Ioo_zpow r3 s3 (by norm_num)]; norm_num; ring
  have e3 : ∫ x in Ioo (b.l3 : ℝ) b.h3, i3 x = (1 / (b.l3 : ℝ) ^ 2 - 1 / (b.h3 : ℝ) ^ 2) / 2 := by
    simp only [i3]; rw [integral_Ioo_zpow r3 s3 (by norm_num)]; norm_num; ring
  rw [e1 r0 s0, e1 r1 s1, e1 r2 s2, e0 s0, e0 s1, e0 s2, e2, e3]
  ring

end Goldbach1745928.V7.Upper.Num
