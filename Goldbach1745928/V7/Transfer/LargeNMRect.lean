import Goldbach1745928.V7.Transfer.LargeNMDefs

/-!
# V7 `lem:completed-intervals` in `kern` form

The kernel sum over a weighted rectangle `u·[A, A+L)·[B, B+M)`, summed over moduli `d ≤ Q`
with bounded coefficients supported on `(d, N) = 1`, is `≪ Cc Q^{3/2+ε} w(L) v(M)`
(from `weighted_long_modulus_sum`; if `(u, d) > 1` the kernel vanishes).
-/

open Finset
open scoped Classical

namespace Goldbach1745928.V7.Transfer

open Goldbach1745928.FourierCompletion in
theorem kern_mul_eq_zero {N d u x y : ℕ} (hdN : d.Coprime N) (hu : ¬ u.Coprime d) :
    kern N d (u * x * y) = 0 := by
  have h1 : ¬ (u * x * y).Coprime d := fun h =>
    hu (Nat.Coprime.coprime_dvd_left (by rw [mul_assoc]; exact dvd_mul_right _ _) h)
  have h2 : ¬ (((u * x * y : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD (d : ℤ)]) := by
    intro h
    rw [Int.natCast_modEq_iff] at h
    apply h1
    have := h.gcd_eq
    unfold Nat.Coprime
    rw [this, Nat.gcd_comm]; exact hdN
  unfold kern; rw [if_neg h2, if_neg h1]; simp

theorem exists_inv_mul {N d u : ℕ} [NeZero d] (hdN : d.Coprime N) (hu : u.Coprime d) :
    ∃ a : ℕ, a.Coprime d ∧ a * u ≡ N [MOD d] := by
  let U : (ZMod d)ˣ := ZMod.unitOfCoprime N hdN.symm * (ZMod.unitOfCoprime u hu)⁻¹
  refine ⟨(U : ZMod d).val, ZMod.val_coe_unit_coprime U, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
  have : ((ZMod.unitOfCoprime u hu : (ZMod d)ˣ) : ZMod d) = (u : ZMod d) := rfl
  rw [← this, ← Units.val_mul]
  simp [U, ZMod.coe_unitOfCoprime]

open Goldbach1745928.FourierCompletion in
theorem kern_mul_eq_pairError {N d u a x y : ℕ} (hu : u.Coprime d)
    (ha : a * u ≡ N [MOD d]) : kern N d (u * x * y) = pairError d a x y := by
  have e1 : (((u * x * y : ℕ) : ℤ) ≡ (N : ℤ) [ZMOD (d : ℤ)]) ↔ x * y ≡ a [MOD d] := by
    rw [Int.natCast_modEq_iff]
    constructor
    · intro h
      have h' : u * (x * y) ≡ u * a [MOD d] := by
        rw [← mul_assoc, mul_comm u a]; exact h.trans ha.symm
      exact Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hu) h'
    · intro h
      rw [mul_assoc]
      exact (h.mul_left u).trans (by rw [mul_comm]; exact ha)
  have e2 : (u * x * y).Coprime d ↔ (x * y).Coprime d := by
    rw [mul_assoc, Nat.coprime_mul_iff_left]; exact ⟨fun h => h.2, fun h => ⟨hu, h⟩⟩
  simp only [kern, pairError]
  rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
  split_ifs <;> simp

theorem rect_kern_bound {ε : ℝ} (hε : 0 < ε) : ∃ C > 0, ∀ (N Q : ℕ) (c : ℕ → ℝ) (Cc : ℝ),
    1 ≤ Q → (∀ d, |c d| ≤ Cc) → (∀ d, c d ≠ 0 → d.Coprime N) →
    ∀ (u A B L M : ℕ) (w v : ℕ → ℝ), 1 ≤ u → Monotone w → Monotone v → 0 ≤ w 0 → 0 ≤ v 0 →
      |∑ d ∈ Icc 1 Q, c d * ∑ i ∈ range L, ∑ j ∈ range M,
          w i * (v j * kern N d (u * (A + i) * (B + j)))| ≤
        C * Cc * (Q : ℝ) ^ (3 / 2 + ε) * w L * v M := by
  obtain ⟨C, hC, hW⟩ := Goldbach1745928.FourierCompletion.weighted_long_modulus_sum hε
  refine ⟨C, hC, ?_⟩
  intro N Q c Cc hQ hc hcN u A B L M w v _hu hw hv hw0 hv0
  have hwL : 0 ≤ w L := hw0.trans (hw (Nat.zero_le _))
  have hvM : 0 ≤ v M := hv0.trans (hv (Nat.zero_le _))
  have hCc0 : 0 ≤ Cc := (abs_nonneg _).trans (hc 0)
  rcases hCc0.eq_or_lt with hCc | hCc
  · have hc0 : ∀ d, c d = 0 := fun d => abs_nonpos_iff.mp (hCc ▸ hc d)
    simp [hc0, ← hCc]
  have hex : ∀ d, ∃ a : ℕ, 0 < d → d.Coprime N → u.Coprime d →
      a.Coprime d ∧ a * u ≡ N [MOD d] := by
    intro d
    by_cases h : 0 < d ∧ d.Coprime N ∧ u.Coprime d
    · have : NeZero d := ⟨h.1.ne'⟩
      obtain ⟨a, ha⟩ := exists_inv_mul h.2.1 h.2.2
      exact ⟨a, fun _ _ _ => ha⟩
    · exact ⟨0, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose a ha using hex
  set Q' := (Icc 1 Q).filter (fun d => d.Coprime N ∧ u.Coprime d) with hQ'
  set row : ℕ → ℝ := fun d => ∑ i ∈ range L, ∑ j ∈ range M,
    w i * (v j * Goldbach1745928.FourierCompletion.pairError d (a d) (A + i) (B + j)) with hrow
  have hsum : ∑ d ∈ Icc 1 Q, c d * ∑ i ∈ range L, ∑ j ∈ range M,
      w i * (v j * kern N d (u * (A + i) * (B + j))) = Cc * ∑ d ∈ Q', (c d / Cc) * row d := by
    rw [mul_sum, hQ', sum_filter]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : 0 < d := (mem_Icc.mp hd).1
    split_ifs with h
    · obtain ⟨_, hae⟩ := ha d hd0 h.1 h.2
      rw [← mul_assoc, mul_div_cancel₀ _ hCc.ne']
      congr 1
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [kern_mul_eq_pairError h.2 hae]
    · by_cases hcd : c d = 0
      · simp [hcd]
      · have h1 := hcN d hcd
        have h2 : ¬ u.Coprime d := fun h2 => h ⟨h1, h2⟩
        simp [kern_mul_eq_zero h1 h2]
  rw [hsum, abs_mul, abs_of_pos hCc]
  have hb := hW Q A B L M hQ Q' (filter_subset _ _) (fun d => c d / Cc) a
    (fun d _ => by rw [abs_div, abs_of_pos hCc, div_le_one hCc]; exact hc d)
    (fun d hd => by
      obtain ⟨hd1, h⟩ := mem_filter.mp hd
      exact (ha d (mem_Icc.mp hd1).1 h.1 h.2).1) w v hw hv hw0 hv0
  calc Cc * |∑ d ∈ Q', c d / Cc * row d| ≤ Cc * (C * (Q : ℝ) ^ (3 / 2 + ε) * w L * v M) :=
        mul_le_mul_of_nonneg_left hb hCc.le
    _ = _ := by ring

end Goldbach1745928.V7.Transfer
