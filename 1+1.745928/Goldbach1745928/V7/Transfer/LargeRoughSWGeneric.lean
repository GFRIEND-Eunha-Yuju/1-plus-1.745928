import Goldbach1745928.V7.Transfer.LargeRoughSWTail

/-!
# `lem:rough-sw` helpers: the generic bound

If `1_{(n,D)=1} a(n) = ∑_{b ∣ n} h(b) g(n/b)` with `h` supported on `D`-smooth `b`, `|h| ≤ 1`,
`|g| ≤ 1`, then the plain discrepancy of `1_{(n,D)=1} a(n)` on `(L,R]` is at most
`∑_{b ≤ U^{1/2}} E(b) + tailK · U τ(d)^3 / (log U)^A`, where `E(b)` bounds the plain
discrepancies of `g` on `(L/b, R/b]`.
-/

open Finset
open scoped ArithmeticFunction.Moebius

namespace Goldbach1745928.V7.Transfer.RoughSW

open Goldbach1745928.V7.Lichtman

theorem abs_mu_real (n : ℕ) : |(μ n : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one

theorem card_le_Y {Y : ℝ} (hY : 0 ≤ Y) (R : ℕ) :
    ((#{b ∈ Icc 1 R | ((b : ℕ) : ℝ) ≤ Y} : ℕ) : ℝ) ≤ Y := by
  have h1 : {b ∈ Icc 1 R | ((b : ℕ) : ℝ) ≤ Y} ⊆ Icc 1 ⌊Y⌋₊ := by
    intro b hb
    rw [mem_filter, mem_Icc] at hb
    rw [mem_Icc]
    exact ⟨hb.1.1, Nat.le_floor hb.2⟩
  have h2 := card_le_card h1
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h2
  exact le_trans (by exact_mod_cast h2) (Nat.floor_le hY)

/-- The `x`-level facts used throughout, for `x ≥ X₀(δ)` and `x^{3δ} ≤ U ≤ x`. -/
theorem x_facts {δ : ℝ} (hδ : 0 < δ) : ∃ X₀ : ℝ, ∀ x, X₀ ≤ x → ∀ U, x ^ (3 * δ) ≤ U → U ≤ x →
    1 ≤ Real.log (Real.log x) ∧ 2 * Real.log (Real.log x) ^ 3 ≤ Real.log x ∧ 1 ≤ x ∧
      0 < U ∧ 1 ≤ Real.log U ∧ 0 ≤ z0 x := by
  obtain ⟨X₀, hX⟩ := eventually_x hδ 1
  refine ⟨X₀, fun x hx U hxU hUx => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hX x hx
  have hx0 : 0 < x := by linarith
  have hU0 : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hxU
  refine ⟨h1, h2, h4, hU0, ?_, (Real.rpow_pos_of_pos hx0 _).le⟩
  have := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hxU
  rw [Real.log_rpow hx0] at this
  linarith

theorem primeFactors_D_subset {d : ℕ} (hd : d ≠ 0) (m : ℕ) :
    (d * primorial m).primeFactors ⊆ Nat.primesBelow (m + 1) ∪ d.primeFactors := by
  rw [Nat.primeFactors_mul hd (primorial_pos m).ne', union_comm]
  exact union_subset_union (primeFactors_primorial_subset m) subset_rfl

theorem generic_bound {δ c A x U : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hA : 0 < A)
    (hMert : ∀ z : ℝ, 3 ≤ z →
      ∏ p ∈ Nat.primesBelow (⌊z⌋₊ + 1), (1 + 24 / (p : ℝ)) ≤ (Real.log z / c) ^ 24)
    (hx1 : 1 ≤ Real.log (Real.log x)) (hx2 : 2 * Real.log (Real.log x) ^ 3 ≤ Real.log x)
    (hx : 1 ≤ x) (hU0 : 0 < U) (hU1 : 1 ≤ Real.log U) (hUx : U ≤ x)
    (hxU : x ^ (3 * δ) ≤ U) {a g h : ℕ → ℝ} (hg : ∀ m, |g m| ≤ 1) {d : ℕ} (hd : d ≠ 0)
    (hh : ∀ b, |h b| ≤ if b.primeFactors ⊆ (d * primorial ⌊z0 x⌋₊).primeFactors then 1 else 0)
    (hid : ∀ n, n ≠ 0 → (if n.Coprime (d * primorial ⌊z0 x⌋₊) then a n else 0) =
      ∑ b ∈ n.divisors, h b * g (n / b))
    {q c' : ℕ} (hq : 0 < q) (hc' : c'.Coprime q) (L R : ℕ) (hR : (R : ℝ) ≤ 2 * U)
    (E : ℕ → ℝ) (hE0 : ∀ b, 0 ≤ E b)
    (hE : ∀ b ∈ Icc 1 R, (b : ℝ) ≤ U ^ (1 / 2 : ℝ) → ∀ r, r.Coprime q →
      |pdisc g q r (L / b) (R / b)| ≤ E b) :
    |pdisc (fun n => if n.Coprime (d * primorial ⌊z0 x⌋₊) then a n else 0) q c' L R| ≤
      ∑ b ∈ Icc 1 R with ((b : ℕ) : ℝ) ≤ U ^ (1 / 2 : ℝ), E b +
        tailK δ c A * U * (d.divisors.card : ℝ) ^ 3 / Real.log U ^ A := by
  set D := d * primorial ⌊z0 x⌋₊
  have hexp := pdisc_expand (G := fun n => if n.Coprime D then a n else 0) (g := g) (h := h)
    hid hq hc' L R (fun b => if ((b : ℕ) : ℝ) ≤ U ^ (1 / 2 : ℝ) then E b else 2 * R / b)
    (fun b hb r hr => by
      split_ifs with hbY
      · exact hE b hb hbY r hr
      · refine (pdisc_trivial hg hq r _ _).trans ?_
        have : (((R / b : ℕ) : ℕ) : ℝ) ≤ (R : ℝ) / b := Nat.cast_div_le
        rw [mul_div_assoc]
        linarith)
  refine hexp.trans ((split_bound hh _ R E hE0).trans (add_le_add le_rfl ?_))
  exact tail_total hδ hc hA hMert hx1 hx2 hx hU0 hU1 hUx hxU hd
    (primeFactors_D_subset hd _) R hR

end Goldbach1745928.V7.Transfer.RoughSW
