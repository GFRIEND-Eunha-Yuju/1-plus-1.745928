import Goldbach1745928.V7.Weight.BuchstabPGConv

/-!
# Second-order cell integration (eunha2, pair gain)

For a cell lower bound
`low(x,y,u) = cM·N(x,y,u) + cP·G(Q(x,y)/u − 2) − cN·G(R(x,y)/u + ρ − 1)`
(`N, Q, R` affine, `G` convex increasing) the triple integral over a box is bounded below by
`vol·[cM·N(c) + cP·G(Q(c)/u_c − 2) − cN·avg₈ G(R(v)/u_v + ρ − 1)]`
(Jensen at the center for the `+` part, trapezoid at the vertices for the `−` part).
-/

namespace Goldbach1745928.V7.Weight

open Real MeasureTheory Set intervalIntegral

/-! ## One-dimensional pieces -/

theorem integral_affine' (p q a b : ℝ) :
    ∫ t in a..b, (p + q * t) = (b - a) * (p + q * ((a + b) / 2)) := by
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

theorem jensen_aff {a b : ℝ} (hab : a < b) (p q : ℝ) :
    (b - a) * pgG (p + q * ((a + b) / 2)) ≤ ∫ t in a..b, pgG (p + q * t) :=
  convex_integral_ge_mid hab (pgG_comp_convex (convexOn_affine p q _ (convex_Icc a b)))
    (continuous_pgG.comp (by fun_prop : Continuous fun t : ℝ => p + q * t)).continuousOn

theorem trap_aff {a b : ℝ} (hab : a < b) (p q : ℝ) :
    ∫ t in a..b, pgG (p + q * t) ≤ (b - a) * (pgG (p + q * a) + pgG (p + q * b)) / 2 :=
  convex_integral_le_trap hab (pgG_comp_convex (convexOn_affine p q _ (convex_Icc a b)))
    (continuous_pgG.comp (by fun_prop : Continuous fun t : ℝ => p + q * t)).continuousOn

theorem convexOn_inv_Icc {q0 : ℝ} (q1 : ℝ) (hq : 0 ≤ q0) {a b : ℝ} (ha : 0 < a) :
    ConvexOn ℝ (Icc a b) (fun u => q0 / u + q1) :=
  (convexOn_inv_affine q1 hq).subset (fun _u hu => lt_of_lt_of_le ha hu.1) (convex_Icc a b)

theorem continuousOn_inv_aff (q0 q1 : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun u => pgG (q0 / u + q1)) (Icc a b) :=
  continuous_pgG.comp_continuousOn
    ((continuousOn_const.div continuousOn_id fun _u hu => (lt_of_lt_of_le ha hu.1).ne').add
      continuousOn_const)

theorem jensen_inv {a b : ℝ} (ha : 0 < a) (hab : a < b) {q0 : ℝ} (q1 : ℝ) (hq : 0 ≤ q0) :
    (b - a) * pgG (q0 / ((a + b) / 2) + q1) ≤ ∫ u in a..b, pgG (q0 / u + q1) :=
  convex_integral_ge_mid hab (pgG_comp_convex (convexOn_inv_Icc q1 hq ha))
    (continuousOn_inv_aff q0 q1 ha)

theorem trap_inv {a b : ℝ} (ha : 0 < a) (hab : a < b) {q0 : ℝ} (q1 : ℝ) (hq : 0 ≤ q0) :
    ∫ u in a..b, pgG (q0 / u + q1) ≤ (b - a) * (pgG (q0 / a + q1) + pgG (q0 / b + q1)) / 2 :=
  convex_integral_le_trap hab (pgG_comp_convex (convexOn_inv_Icc q1 hq ha))
    (continuousOn_inv_aff q0 q1 ha)

/-- Generic 1D step: affine + `cP·G(affine)` − `cN·Σ G(affine)`. -/
theorem int_gen {a b : ℝ} (hab : a < b) (A B cP p q cN : ℝ) (n : ℕ) (r s : ℕ → ℝ)
    (hcP : 0 ≤ cP) (hcN : 0 ≤ cN) {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b)
    (hlow : ∀ t ∈ Ioo a b, A + B * t + cP * pgG (p + q * t) -
      cN * ∑ i ∈ Finset.range n, pgG (r i + s i * t) ≤ g t) :
    (b - a) * (A + B * ((a + b) / 2) + cP * pgG (p + q * ((a + b) / 2)) -
      cN * ∑ i ∈ Finset.range n, (pgG (r i + s i * a) + pgG (r i + s i * b)) / 2) ≤
      ∫ t in a..b, g t := by
  have cG : ∀ p q : ℝ, Continuous fun t => pgG (p + q * t) := fun p q =>
    continuous_pgG.comp (by fun_prop)
  have iS : IntervalIntegrable (fun t => ∑ i ∈ Finset.range n, pgG (r i + s i * t)) volume a b :=
    Continuous.intervalIntegrable (continuous_finsetSum _ fun i _ => cG _ _) _ _
  have iAff : IntervalIntegrable (fun t => A + B * t) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have iP : IntervalIntegrable (fun t => pgG (p + q * t)) volume a b :=
    (cG p q).intervalIntegrable _ _
  have iL : IntervalIntegrable (fun t => A + B * t + cP * pgG (p + q * t) -
      cN * ∑ i ∈ Finset.range n, pgG (r i + s i * t)) volume a b :=
    (iAff.add (iP.const_mul _)).sub (iS.const_mul _)
  have h1 := intervalIntegral.integral_mono_on_of_le_Ioo hab.le iL hg hlow
  rw [intervalIntegral.integral_sub (iAff.add (iP.const_mul _)) (iS.const_mul _),
    intervalIntegral.integral_add iAff (iP.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_affine',
    intervalIntegral.integral_finsetSum fun i _ => (cG _ _).intervalIntegrable _ _] at h1
  have hJ := jensen_aff hab p q
  have hT : ∑ i ∈ Finset.range n, ∫ t in a..b, pgG (r i + s i * t) ≤
      (b - a) * ∑ i ∈ Finset.range n, (pgG (r i + s i * a) + pgG (r i + s i * b)) / 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by
      have := trap_aff hab (r i) (s i); linarith
  have := mul_le_mul_of_nonneg_left hJ hcP
  have := mul_le_mul_of_nonneg_left hT hcN
  nlinarith

/-! ## The cell lower bound -/

structure PGL where
  n0 : ℝ
  nx : ℝ
  ny : ℝ
  nu : ℝ
  q0 : ℝ
  qx : ℝ
  qy : ℝ
  r0 : ℝ
  rx : ℝ
  ry : ℝ
  ρ : ℝ
  cM : ℝ
  cP : ℝ
  cN : ℝ

namespace PGL

variable (c : PGL)

def N (x y u : ℝ) : ℝ := c.n0 + c.nx * x + c.ny * y + c.nu * u
def Q (x y : ℝ) : ℝ := c.q0 + c.qx * x + c.qy * y
def R (x y : ℝ) : ℝ := c.r0 + c.rx * x + c.ry * y

noncomputable def low (x y u : ℝ) : ℝ :=
  c.cM * c.N x y u + c.cP * pgG (c.Q x y / u - 2) - c.cN * pgG (c.R x y / u + (c.ρ - 1))

/-- After the `u`-integration over `[u0,u1]`. -/
noncomputable def phi (u0 u1 x y : ℝ) : ℝ :=
  c.cM * c.N x y ((u0 + u1) / 2) + c.cP * pgG (c.Q x y / ((u0 + u1) / 2) - 2) -
    c.cN * (pgG (c.R x y / u0 + (c.ρ - 1)) + pgG (c.R x y / u1 + (c.ρ - 1))) / 2

/-- After the `y`-integration over `[y0,y1]`. -/
noncomputable def psi (u0 u1 y0 y1 x : ℝ) : ℝ :=
  c.cM * c.N x ((y0 + y1) / 2) ((u0 + u1) / 2) +
    c.cP * pgG (c.Q x ((y0 + y1) / 2) / ((u0 + u1) / 2) - 2) -
    c.cN * ((pgG (c.R x y0 / u0 + (c.ρ - 1)) + pgG (c.R x y0 / u1 + (c.ρ - 1))) +
      (pgG (c.R x y1 / u0 + (c.ρ - 1)) + pgG (c.R x y1 / u1 + (c.ρ - 1)))) / 4

/-- The final cell value (per unit volume). -/
noncomputable def val (u0 u1 y0 y1 x0 x1 : ℝ) : ℝ :=
  c.cM * c.N ((x0 + x1) / 2) ((y0 + y1) / 2) ((u0 + u1) / 2) +
    c.cP * pgG (c.Q ((x0 + x1) / 2) ((y0 + y1) / 2) / ((u0 + u1) / 2) - 2) -
    c.cN * (((pgG (c.R x0 y0 / u0 + (c.ρ - 1)) + pgG (c.R x0 y0 / u1 + (c.ρ - 1))) +
      (pgG (c.R x0 y1 / u0 + (c.ρ - 1)) + pgG (c.R x0 y1 / u1 + (c.ρ - 1)))) +
      ((pgG (c.R x1 y0 / u0 + (c.ρ - 1)) + pgG (c.R x1 y0 / u1 + (c.ρ - 1))) +
      (pgG (c.R x1 y1 / u0 + (c.ρ - 1)) + pgG (c.R x1 y1 / u1 + (c.ρ - 1))))) / 8

theorem int_u {x y u0 u1 : ℝ} (hu0 : 0 < u0) (h01 : u0 < u1) (hQ : 0 ≤ c.Q x y)
    (hR : 0 ≤ c.R x y) (hcP : 0 ≤ c.cP) (hcN : 0 ≤ c.cN) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume u0 u1) (hlow : ∀ u ∈ Ioo u0 u1, c.low x y u ≤ f u) :
    (u1 - u0) * c.phi u0 u1 x y ≤ ∫ u in u0..u1, f u := by
  have cA : ContinuousOn (fun u => c.N x y u) (Icc u0 u1) := by unfold N; fun_prop
  have cB := continuousOn_inv_aff (c.Q x y) (-2) hu0 (b := u1)
  have cC := continuousOn_inv_aff (c.R x y) (c.ρ - 1) hu0 (b := u1)
  have iA := cA.intervalIntegrable_of_Icc (μ := volume) h01.le
  have iB := cB.intervalIntegrable_of_Icc (μ := volume) h01.le
  have iC := cC.intervalIntegrable_of_Icc (μ := volume) h01.le
  have elow : c.low x y = fun u => c.cM * c.N x y u + c.cP * pgG (c.Q x y / u + -2) -
      c.cN * pgG (c.R x y / u + (c.ρ - 1)) := by
    funext u; simp only [low, sub_eq_add_neg]
  have iL : IntervalIntegrable (c.low x y) volume u0 u1 := by
    rw [elow]; exact ((iA.const_mul _).add (iB.const_mul _)).sub (iC.const_mul _)
  have h1 := intervalIntegral.integral_mono_on_of_le_Ioo h01.le iL hf hlow
  rw [elow, intervalIntegral.integral_sub ((iA.const_mul _).add (iB.const_mul _)) (iC.const_mul _),
    intervalIntegral.integral_add (iA.const_mul _) (iB.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h1
  have hN : ∫ u in u0..u1, c.N x y u = (u1 - u0) * c.N x y ((u0 + u1) / 2) := by
    have := integral_affine' (c.n0 + c.nx * x + c.ny * y) c.nu u0 u1
    simp only [N]; exact this
  have hJ := jensen_inv hu0 h01 (-2) hQ
  have hT := trap_inv hu0 h01 (c.ρ - 1) hR
  rw [hN] at h1
  have e : (u1 - u0) * c.phi u0 u1 x y = c.cM * ((u1 - u0) * c.N x y ((u0 + u1) / 2)) +
      c.cP * ((u1 - u0) * pgG (c.Q x y / ((u0 + u1) / 2) + -2)) -
      c.cN * ((u1 - u0) * (pgG (c.R x y / u0 + (c.ρ - 1)) + pgG (c.R x y / u1 + (c.ρ - 1))) / 2) := by
    simp only [phi, sub_eq_add_neg]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_left hJ hcP
  have := mul_le_mul_of_nonneg_left hT hcN
  linarith

theorem int_y {x u0 u1 y0 y1 : ℝ} (hy : y0 < y1) (hcP : 0 ≤ c.cP) (hcN : 0 ≤ c.cN)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume y0 y1)
    (hlow : ∀ y ∈ Ioo y0 y1, c.phi u0 u1 x y ≤ g y) :
    (y1 - y0) * c.psi u0 u1 y0 y1 x ≤ ∫ y in y0..y1, g y := by
  set uc := (u0 + u1) / 2
  have h := int_gen hy (c.cM * (c.n0 + c.nx * x + c.nu * uc)) (c.cM * c.ny) c.cP
    ((c.q0 + c.qx * x) / uc - 2) (c.qy / uc) (c.cN / 2) 2
    (fun i => if i = 0 then (c.r0 + c.rx * x) / u0 + (c.ρ - 1) else (c.r0 + c.rx * x) / u1 + (c.ρ - 1))
    (fun i => if i = 0 then c.ry / u0 else c.ry / u1) hcP (by linarith) hg (fun y hy' => by
      refine le_trans (le_of_eq ?_) (hlow y hy')
      simp only [phi, N, Q, R, Finset.sum_range_succ, Finset.sum_range_zero, uc]
      norm_num
      ring_nf)
  refine le_trans (le_of_eq ?_) h
  simp only [psi, N, Q, R, Finset.sum_range_succ, Finset.sum_range_zero, uc]
  norm_num
  ring_nf
  try simp

theorem int_x {u0 u1 y0 y1 x0 x1 : ℝ} (hx : x0 < x1) (hcP : 0 ≤ c.cP) (hcN : 0 ≤ c.cN)
    {g : ℝ → ℝ} (hg : IntervalIntegrable g volume x0 x1)
    (hlow : ∀ x ∈ Ioo x0 x1, c.psi u0 u1 y0 y1 x ≤ g x) :
    (x1 - x0) * c.val u0 u1 y0 y1 x0 x1 ≤ ∫ x in x0..x1, g x := by
  set uc := (u0 + u1) / 2
  set yc := (y0 + y1) / 2
  have h := int_gen hx (c.cM * (c.n0 + c.ny * yc + c.nu * uc)) (c.cM * c.nx) c.cP
    ((c.q0 + c.qy * yc) / uc - 2) (c.qx / uc) (c.cN / 4) 4
    (fun i => (c.r0 + c.ry * (if i < 2 then y0 else y1)) / (if i % 2 = 0 then u0 else u1) + (c.ρ - 1))
    (fun i => c.rx / (if i % 2 = 0 then u0 else u1)) hcP (by linarith) hg (fun x hx' => by
      refine le_trans (le_of_eq ?_) (hlow x hx')
      simp only [psi, N, Q, R, Finset.sum_range_succ, Finset.sum_range_zero, uc, yc]
      norm_num
      ring_nf)
  refine le_trans (le_of_eq ?_) h
  simp only [val, N, Q, R, Finset.sum_range_succ, Finset.sum_range_zero, uc, yc]
  norm_num
  ring_nf
  try simp

end PGL

end Goldbach1745928.V7.Weight
