import Goldbach1745928.V7.Upper.Num.BoxInt

/-! # Boxes in `Fin 3 → ℝ` for the `U` integral

`B3` is a rational box; `emb` embeds `(x, y, z)` as `(x, y, z, 0)` so that the affine forms and
cap pieces of `Aff.lean`/`Pieces.lean` apply (with `B3.toBx`, `t₃ ∈ [0, 0]`).
`setIntegral_psiU`: `∫_{cell} [K + (g₀ + g₁ x + g₂ y)/z] / (x y z²)` in closed form. -/

namespace Goldbach1745928.V7.Upper.Num

open Set MeasureTheory Finset

structure B3 where
  l0 : ℚ
  l1 : ℚ
  l2 : ℚ
  h0 : ℚ
  h1 : ℚ
  h2 : ℚ
  deriving DecidableEq, Repr

def emb (t : Fin 3 → ℝ) : Fin 4 → ℝ := ![t 0, t 1, t 2, 0]

namespace B3

def toBx (b : B3) : Bx := ⟨b.l0, b.l1, b.l2, 0, b.h0, b.h1, b.h2, 0⟩

def loR (b : B3) : Fin 3 → ℝ := ![b.l0, b.l1, b.l2]
def hiR (b : B3) : Fin 3 → ℝ := ![b.h0, b.h1, b.h2]

def cell (b : B3) : Set (Fin 3 → ℝ) := Set.univ.pi fun i => Ioo (b.loR i) (b.hiR i)

def box (b : B3) : Set (Fin 3 → ℝ) := Icc b.loR b.hiR

def Mem (b : B3) (t : Fin 3 → ℝ) : Prop :=
  (b.l0 : ℝ) ≤ t 0 ∧ t 0 ≤ b.h0 ∧ (b.l1 : ℝ) ≤ t 1 ∧ t 1 ≤ b.h1 ∧
    (b.l2 : ℝ) ≤ t 2 ∧ t 2 ≤ b.h2

theorem mem_of_box {b : B3} {t : Fin 3 → ℝ} (ht : t ∈ b.box) : b.Mem t := by
  obtain ⟨h1, h2⟩ := ht
  have a0 := h1 0; have a1 := h1 1; have a2 := h1 2
  have b0 := h2 0; have b1 := h2 1; have b2 := h2 2
  simp only [loR, hiR] at a0 a1 a2 b0 b1 b2
  exact ⟨a0, b0, a1, b1, a2, b2⟩

theorem mem_box {b : B3} {t : Fin 3 → ℝ} (ht : b.Mem t) : t ∈ b.box := by
  obtain ⟨a0, b0, a1, b1, a2, b2⟩ := ht
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simpa [loR, hiR]

theorem mem_of_cell {b : B3} {t : Fin 3 → ℝ} (ht : t ∈ b.cell) : b.Mem t := by
  have h0 := ht 0 trivial; have h1 := ht 1 trivial; have h2 := ht 2 trivial
  simp only [loR, hiR, Set.mem_Ioo] at h0 h1 h2
  exact ⟨h0.1.le, h0.2.le, h1.1.le, h1.2.le, h2.1.le, h2.2.le⟩

theorem toBx_mem {b : B3} {t : Fin 3 → ℝ} (ht : b.Mem t) : b.toBx.Mem (emb t) := by
  obtain ⟨a0, b0, a1, b1, a2, b2⟩ := ht
  simp [Bx.Mem, toBx, emb, a0, b0, a1, b1, a2, b2]

theorem cell_measurable (b : B3) : MeasurableSet b.cell :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

theorem box_measurable (b : B3) : MeasurableSet b.box := measurableSet_Icc

theorem cell_ae_eq_box (b : B3) : b.cell =ᵐ[volume] b.box := by
  rw [cell, box, volume_pi]; exact Measure.univ_pi_Ioo_ae_eq_Icc

/-- Positive lower corner and nondegenerate sides. -/
def Pos (b : B3) : Prop :=
  0 < b.l0 ∧ 0 < b.l1 ∧ 0 < b.l2 ∧ b.l0 ≤ b.h0 ∧ b.l1 ≤ b.h1 ∧ b.l2 ≤ b.h2

end B3

@[simp] theorem emb_0 (t : Fin 3 → ℝ) : emb t 0 = t 0 := rfl
@[simp] theorem emb_1 (t : Fin 3 → ℝ) : emb t 1 = t 1 := rfl
@[simp] theorem emb_2 (t : Fin 3 → ℝ) : emb t 2 = t 2 := rfl
@[simp] theorem emb_3 (t : Fin 3 → ℝ) : emb t 3 = 0 := rfl

theorem A4.ev_emb (a : A4) (t : Fin 3 → ℝ) :
    a.ev (emb t) = a.k + a.x0 * t 0 + a.x1 * t 1 + a.x2 * t 2 := by
  simp [A4.ev]

theorem setIntegral_pi_prod3 (lo hi : Fin 3 → ℝ) (f : Fin 3 → ℝ → ℝ) :
    ∫ t in Set.univ.pi (fun i => Ioo (lo i) (hi i)), ∏ i, f i (t i) =
      ∏ i, ∫ x in Ioo (lo i) (hi i), f i x := by
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

theorem integrableOn_pi_prod3 {lo hi : Fin 3 → ℝ} {f : Fin 3 → ℝ → ℝ}
    (hf : ∀ i, IntegrableOn (f i) (Ioo (lo i) (hi i))) :
    IntegrableOn (fun t : Fin 3 → ℝ => ∏ i, f i (t i)) (Set.univ.pi fun i => Ioo (lo i) (hi i)) := by
  unfold IntegrableOn
  rw [volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (f := f) hf

section Prod3

variable (f0 f1 f2 : ℝ → ℝ)

def prod3 (t : Fin 3 → ℝ) : ℝ := f0 (t 0) * f1 (t 1) * f2 (t 2)

theorem prod3_eq (t : Fin 3 → ℝ) : prod3 f0 f1 f2 t = ∏ i, (![f0, f1, f2] i) (t i) := by
  simp [prod3, Fin.prod_univ_three]

theorem setIntegral_prod3 (b : B3) :
    ∫ t in b.cell, prod3 f0 f1 f2 t =
      (∫ x in Ioo (b.l0 : ℝ) b.h0, f0 x) * (∫ x in Ioo (b.l1 : ℝ) b.h1, f1 x) *
        (∫ x in Ioo (b.l2 : ℝ) b.h2, f2 x) := by
  simp_rw [prod3_eq]
  rw [B3.cell, setIntegral_pi_prod3]
  simp [Fin.prod_univ_three, B3.loR, B3.hiR]

variable {f0 f1 f2}

theorem integrableOn_prod3 {b : B3} (h0 : IntegrableOn f0 (Ioo (b.l0 : ℝ) b.h0))
    (h1 : IntegrableOn f1 (Ioo (b.l1 : ℝ) b.h1)) (h2 : IntegrableOn f2 (Ioo (b.l2 : ℝ) b.h2)) :
    IntegrableOn (prod3 f0 f1 f2) b.cell := by
  have : prod3 f0 f1 f2 = fun t => ∏ i, (![f0, f1, f2] i) (t i) := funext (prod3_eq _ _ _)
  rw [this, B3.cell]
  refine integrableOn_pi_prod3 fun i => ?_
  fin_cases i <;> simpa [B3.loR, B3.hiR]

end Prod3

/-- The cell majorant `[K + (g₀ + g₁ x + g₂ y)/z] / (x y z²)`. -/
noncomputable def psiU (K g0 g1 g2 : ℝ) (t : Fin 3 → ℝ) : ℝ :=
  (K + (g0 + g1 * t 0 + g2 * t 1) / t 2) / (t 0 * t 1 * t 2 ^ 2)

/-- `w = 1/(x y z²)`. -/
noncomputable def wU (t : Fin 3 → ℝ) : ℝ := 1 / (t 0 * t 1 * t 2 ^ 2)

theorem setIntegral_psiU {b : B3} (hb : b.Pos) (K g0 g1 g2 : ℝ) :
    ∫ t in b.cell, psiU K g0 g1 g2 t =
      let L0 := Real.log ((b.h0 : ℝ) / b.l0)
      let L1 := Real.log ((b.h1 : ℝ) / b.l1)
      let J2 := (1 / (b.l2 : ℝ) - 1 / b.h2)
      let J3 := (1 / (b.l2 : ℝ) ^ 2 - 1 / (b.h2 : ℝ) ^ 2) / 2
      K * L0 * L1 * J2 + J3 * (g0 * L0 * L1 + g1 * (b.h0 - b.l0) * L1 + g2 * L0 * (b.h1 - b.l1)) := by
  obtain ⟨p0, p1, p2, q0, q1, q2⟩ := hb
  have r0 : (0 : ℝ) < b.l0 := by exact_mod_cast p0
  have r1 : (0 : ℝ) < b.l1 := by exact_mod_cast p1
  have r2 : (0 : ℝ) < b.l2 := by exact_mod_cast p2
  have s0 : (b.l0 : ℝ) ≤ b.h0 := by exact_mod_cast q0
  have s1 : (b.l1 : ℝ) ≤ b.h1 := by exact_mod_cast q1
  have s2 : (b.l2 : ℝ) ≤ b.h2 := by exact_mod_cast q2
  let iv : ℝ → ℝ := fun x => x ^ (-1 : ℤ)
  let i2 : ℝ → ℝ := fun x => x ^ (-2 : ℤ)
  let i3 : ℝ → ℝ := fun x => x ^ (-3 : ℤ)
  let one : ℝ → ℝ := fun x => x ^ (0 : ℤ)
  have hpt : EqOn (psiU K g0 g1 g2) (fun t => K * prod3 iv iv i2 t +
      (g0 * prod3 iv iv i3 t + g1 * prod3 one iv i3 t + g2 * prod3 iv one i3 t)) b.cell := by
    intro t ht
    obtain ⟨a0, -, a1, -, a2, -⟩ := B3.mem_of_cell ht
    have t0 : 0 < t 0 := r0.trans_le a0
    have t1 : 0 < t 1 := r1.trans_le a1
    have t2 : 0 < t 2 := r2.trans_le a2
    simp only [psiU, prod3, iv, i2, i3, one, zpow_neg, zpow_ofNat]
    field_simp
  have I : ∀ (a : ℝ) (f0 f1 f2 : ℝ → ℝ), IntegrableOn f0 (Ioo (b.l0 : ℝ) b.h0) →
      IntegrableOn f1 (Ioo (b.l1 : ℝ) b.h1) → IntegrableOn f2 (Ioo (b.l2 : ℝ) b.h2) →
      IntegrableOn (fun t => a * prod3 f0 f1 f2 t) b.cell := fun a _ _ _ h0 h1 h2 =>
    (integrableOn_prod3 h0 h1 h2).const_mul a
  have z : ∀ {a c : ℝ}, 0 < a → ∀ n : ℤ, IntegrableOn (fun x : ℝ => x ^ n) (Ioo a c) :=
    fun ha n => integrableOn_Ioo_zpow ha n
  have A1 := I K iv iv i2 (z r0 _) (z r1 _) (z r2 _)
  have A2 := I g0 iv iv i3 (z r0 _) (z r1 _) (z r2 _)
  have A3 := I g1 one iv i3 (z r0 _) (z r1 _) (z r2 _)
  have A4' := I g2 iv one i3 (z r0 _) (z r1 _) (z r2 _)
  have B2 : IntegrableOn (fun t => g0 * prod3 iv iv i3 t + g1 * prod3 one iv i3 t) b.cell :=
    A2.add A3
  have B3' : IntegrableOn (fun t => g0 * prod3 iv iv i3 t + g1 * prod3 one iv i3 t +
    g2 * prod3 iv one i3 t) b.cell := B2.add A4'
  rw [setIntegral_congr_fun (B3.cell_measurable b) hpt, integral_add A1 B3',
    integral_add B2 A4', integral_add A2 A3]
  simp only [integral_const_mul, setIntegral_prod3]
  have e1 : ∀ {a c : ℝ}, 0 < a → a ≤ c → ∫ x in Ioo a c, iv x = Real.log (c / a) := by
    intro a c ha hac; simp only [iv, zpow_neg, zpow_one]; exact integral_Ioo_inv ha hac
  have e0 : ∀ {a c : ℝ}, a ≤ c → ∫ x in Ioo a c, one x = c - a := by
    intro a c hac; simp only [one, zpow_zero]; exact integral_Ioo_one hac
  have e2 : ∫ x in Ioo (b.l2 : ℝ) b.h2, i2 x = 1 / (b.l2 : ℝ) - 1 / b.h2 := by
    simp only [i2]; rw [integral_Ioo_zpow r2 s2 (by norm_num)]; norm_num; ring
  have e3 : ∫ x in Ioo (b.l2 : ℝ) b.h2, i3 x = (1 / (b.l2 : ℝ) ^ 2 - 1 / (b.h2 : ℝ) ^ 2) / 2 := by
    simp only [i3]; rw [integral_Ioo_zpow r2 s2 (by norm_num)]; norm_num; ring
  rw [e1 r0 s0, e1 r1 s1, e0 s0, e0 s1, e2, e3]
  ring

theorem integrableOn_psiU {b : B3} (hb : b.Pos) (K g0 g1 g2 : ℝ) :
    IntegrableOn (psiU K g0 g1 g2) b.cell := by
  obtain ⟨p0, p1, p2, -, -, -⟩ := hb
  have r0 : (0 : ℝ) < b.l0 := by exact_mod_cast p0
  have r1 : (0 : ℝ) < b.l1 := by exact_mod_cast p1
  have r2 : (0 : ℝ) < b.l2 := by exact_mod_cast p2
  let iv : ℝ → ℝ := fun x => x ^ (-1 : ℤ)
  let i2 : ℝ → ℝ := fun x => x ^ (-2 : ℤ)
  let i3 : ℝ → ℝ := fun x => x ^ (-3 : ℤ)
  let one : ℝ → ℝ := fun x => x ^ (0 : ℤ)
  have hpt : EqOn (fun t => K * prod3 iv iv i2 t +
      (g0 * prod3 iv iv i3 t + g1 * prod3 one iv i3 t + g2 * prod3 iv one i3 t))
      (psiU K g0 g1 g2) b.cell := by
    intro t ht
    obtain ⟨a0, -, a1, -, a2, -⟩ := B3.mem_of_cell ht
    have t0 : 0 < t 0 := r0.trans_le a0
    have t1 : 0 < t 1 := r1.trans_le a1
    have t2 : 0 < t 2 := r2.trans_le a2
    simp only [psiU, prod3, iv, i2, i3, one, zpow_neg, zpow_ofNat]
    field_simp
  have z : ∀ {a c : ℝ}, 0 < a → ∀ n : ℤ, IntegrableOn (fun x : ℝ => x ^ n) (Ioo a c) :=
    fun ha n => integrableOn_Ioo_zpow ha n
  refine IntegrableOn.congr_fun ?_ hpt (B3.cell_measurable b)
  refine ((integrableOn_prod3 (z r0 _) (z r1 _) (z r2 _)).const_mul K).add ?_
  refine (((integrableOn_prod3 (z r0 _) (z r1 _) (z r2 _)).const_mul g0).add
    ((integrableOn_prod3 (z r0 _) (z r1 _) (z r2 _)).const_mul g1)).add
    ((integrableOn_prod3 (z r0 _) (z r1 _) (z r2 _)).const_mul g2)

end Goldbach1745928.V7.Upper.Num
