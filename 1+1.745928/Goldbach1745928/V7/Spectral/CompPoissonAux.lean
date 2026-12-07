import Goldbach1745928.V7.Spectral.Thm102

/-!
# Helpers for `Compl.innerD_hasSum` (owner: yuju)

Residue splitting of the `d`-sum, Poisson summation for `t ↦ G(qt)`, and the substitution
turning the residue sum into a Kloosterman sum.
-/

noncomputable section
open Complex Finset
namespace Goldbach1745928.V7.Spectral
namespace Compl
namespace CP

/-- `e(z/q)` for `z ∈ ℤ/q`. -/
def eq (q : ℕ) (z : ZMod q) : ℂ := eAdd ((z.val : ℝ) / q)

lemma eAdd_int (k : ℤ) : eAdd k = 1 := by
  unfold eAdd
  rw [show 2 * (Real.pi : ℂ) * I * ((k : ℝ) : ℂ) = k * (2 * Real.pi * I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eAdd_congr (q : ℕ) (hq : 0 < q) (A B : ℤ) (h : (A : ZMod q) = B) :
    eAdd ((A : ℝ) / q) = eAdd ((B : ℝ) / q) := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub A B q).mp h
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have : (B : ℝ) / q = A / q + k := by
    have : (B : ℝ) = A + q * k := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hk; push_cast at this; linarith
    rw [this]; field_simp
  rw [this, Kl.eAdd_add, eAdd_int, mul_one]

lemma eAdd_eq (q : ℕ) [NeZero q] (A : ℤ) : eAdd ((A : ℝ) / q) = eq q (A : ZMod q) := by
  unfold eq
  rw [eAdd_congr q (Nat.pos_of_neZero q) A ((A : ZMod q).val : ℤ) (by simp), Int.cast_natCast]

lemma sum_U (q : ℕ) [NeZero q] (φ : ZMod q → ℂ) :
    ∑ x ∈ (Finset.range q).filter (fun x => Nat.Coprime x q), φ x =
      ∑ u : (ZMod q)ˣ, φ u := by
  refine Finset.sum_bij' (fun x hx => ZMod.unitOfCoprime x (Finset.mem_filter.mp hx).2)
    (fun u _ => (u : ZMod q).val) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro u _
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hx.1]
  · intro u _; ext; simp [ZMod.coe_unitOfCoprime]
  · intro x hx; simp [ZMod.coe_unitOfCoprime]

lemma invMod_cast (q u : ℕ) [NeZero q] : ((invMod u q : ℕ) : ZMod q) = (u : ZMod q)⁻¹ := by
  unfold invMod; rw [ZMod.natCast_zmod_val]

lemma kl_eq (q : ℕ) [NeZero q] (M N : ℤ) :
    kloosterman M N q = ∑ u : (ZMod q)ˣ, eq q (M * (u : ZMod q) + N * (u : ZMod q)⁻¹) := by
  unfold kloosterman
  rw [← sum_U q (fun z => eq q (M * z + N * z⁻¹))]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := eAdd_eq q (M * x + N * (invMod x q : ℕ))
  push_cast at this
  rw [this, invMod_cast]

lemma T_eq (q : ℕ) [NeZero q] (r : ℕ) (hr : Nat.Coprime r q) (A sgn : ℤ)
    (hsgn : sgn = 1 ∨ sgn = -1) (m : ℕ) :
    ∑ x ∈ (Finset.range q).filter (fun x => Nat.Coprime x q),
      eAdd (((A * (invMod (r * x) q : ℕ) + sgn * m * x : ℤ) : ℝ) / q) =
      kloosterman ((m * invMod r q : ℕ) : ℤ) (sgn * A) q := by
  rw [kl_eq]
  refine (Finset.sum_congr rfl fun x _ => ?_).trans
    (sum_U q (fun z => eq q (A * (r * z)⁻¹ + sgn * m * z))) |>.trans ?_
  · rw [eAdd_eq]; push_cast; rw [invMod_cast]; push_cast; rfl
  set R := ZMod.unitOfCoprime r hr
  have hR : (r : ZMod q) = R := (ZMod.coe_unitOfCoprime r hr).symm
  obtain ⟨S, hS, hS2⟩ : ∃ S : (ZMod q)ˣ, (S : ZMod q) = sgn ∧ S * S = 1 := by
    rcases hsgn with rfl | rfl
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨-1, by simp, by simp⟩
  refine Fintype.sum_equiv (Equiv.mulLeft (S * R)) _ _ fun u => ?_
  congr 1
  simp only [Equiv.coe_mulLeft, hR, ZMod.inv_coe_unit, ← Units.val_mul, mul_inv_rev]
  push_cast
  rw [invMod_cast, hR, ZMod.inv_coe_unit]
  have h1 : ((R⁻¹ : (ZMod q)ˣ) : ZMod q) * R = 1 := by simp
  have h2 : ((S⁻¹ : (ZMod q)ˣ) : ZMod q) = S := by
    rw [show S⁻¹ = S from inv_eq_of_mul_eq_one_left hS2]
  have h3 : (S : ZMod q) * S = 1 := by rw [← Units.val_mul, hS2, Units.val_one]
  rw [h2, ← hS]
  linear_combination -(↑m * ↑u : ZMod q) * (S : ZMod q) * h1 - (A : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * ((R⁻¹ : (ZMod q)ˣ) : ZMod q) * h3

/-- `ǧ(w) = q⁻¹ ∫ G(t) e(-wt/q) dt`. -/
def K (G : ℝ → ℂ) (q : ℝ) (w : ℝ) : ℂ := (1 / (q : ℂ)) * ∫ t : ℝ, G t * eAdd (-(w * t) / q)

lemma fourier_eq (G : ℝ → ℂ) (q : ℝ) (hq : 0 < q) (w : ℝ) :
    FourierTransform.fourier (fun u : ℝ => G (q * u)) w = K G q w := by
  rw [Real.fourier_real_eq]
  have : ∀ v : ℝ, Real.fourierChar (-(v * w)) • G (q * v) =
      (fun t => G t * eAdd (-(w * t) / q)) (q * v) := by
    intro v
    simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, eAdd]
    rw [mul_comm]; congr 2
    field_simp; push_cast; ring
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall this),
    MeasureTheory.Measure.integral_comp_mul_left (fun t => G t * eAdd (-(w * t) / q)), K, abs_of_pos (inv_pos.mpr hq),
    Complex.real_smul]
  push_cast; ring

lemma poisson (G : ℝ → ℂ) (q : ℝ) (hq : 0 < q) (hG : Continuous G) (hGc : HasCompactSupport G)
    (hK : Summable fun h : ℤ => ‖K G q h‖) (x : ℝ) :
    HasSum (fun h : ℤ => K G q h * eAdd (h * x / q)) (∑' k : ℤ, G (x + k * q)) := by
  set f : ℝ → ℂ := fun u => G (q * u)
  have hfc : Continuous f := hG.comp (continuous_const.mul continuous_id)
  have hfs : HasCompactSupport f := by
    have := hGc.comp_smul (G₀ := ℝ) (c := q) hq.ne'
    simpa [smul_eq_mul] using this
  have hO : f =O[Filter.cocompact ℝ] fun x : ℝ => |x| ^ (-(2 : ℝ)) := by
    have hz : f =ᶠ[Filter.cocompact ℝ] 0 := by
      filter_upwards [hfs.isCompact.compl_mem_cocompact] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact hz.trans_isBigO (Asymptotics.isBigO_zero _ _)
  have hF : ∀ h : ℤ, FourierTransform.fourier f h = K G q h := fun h => fourier_eq G q hq h
  have hsum : Summable fun h : ℤ => K G q h * eAdd (h * x / q) := by
    refine Summable.of_norm (hK.congr fun h => ?_)
    rw [norm_mul, Kl.norm_eAdd, mul_one]
  have hP := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hfc (by norm_num : (1:ℝ) < 2)
    hO (by simp_rw [hF]; exact Summable.of_norm hK) (x / q)
  have hL : ∀ k : ℤ, f (x / q + k) = G (x + k * q) := by
    intro k; simp only [f]; congr 1; field_simp
  have hR : ∀ h : ℤ, FourierTransform.fourier f h * fourier h ((x / q : ℝ) : UnitAddCircle) =
      K G q h * eAdd (h * x / q) := by
    intro h; rw [hF, fourier_coe_apply]; congr 1; unfold eAdd; congr 1; push_cast; ring
  simp_rw [hL, hR] at hP
  rw [hP]; exact hsum.hasSum

lemma fiber (G : ℝ → ℂ) (D : ℝ) (hsupp : ∀ t : ℝ, G t ≠ 0 → 0 < t ∧ t ≤ 2 * D)
    (q x : ℕ) (hq : 0 < q) (hx : x < q) :
    ∑ d ∈ (Finset.Icc 1 ⌊2 * D⌋₊).filter (fun d => d % q = x), G d =
      ∑' k : ℤ, G (x + k * q) := by
  set N := ⌊2 * D⌋₊
  rw [tsum_eq_sum (s := (Finset.range (N + 1)).image (fun k : ℕ => (k : ℤ)))]
  · rw [Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)]
    symm
    refine Finset.sum_bij_ne_zero (fun k _ _ => x + k * q) ?_ ?_ ?_ ?_
    · intro k _ hk
      obtain ⟨h1, h2⟩ := hsupp _ hk
      have h1' : 0 < x + k * q := by exact_mod_cast h1
      have h2' : x + k * q ≤ N := Nat.le_floor (by push_cast at h2 ⊢; linarith)
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨h1', h2'⟩, ?_⟩
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    · intro a _ _ b _ _ h
      have : a * q = b * q := by omega
      exact Nat.eq_of_mul_eq_mul_right hq this
    · intro d hd hGd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      refine ⟨d / q, ?_, ?_, ?_⟩
      · simp only [Finset.mem_range]
        have := Nat.div_le_self d q; omega
      · have : x + d / q * q = d := by
          have := Nat.mod_add_div d q; rw [hd.2] at this; rw [mul_comm]; omega
        rw [show ((x : ℝ) + (((d / q : ℕ) : ℤ) : ℝ) * q) = d by
          rw [Int.cast_natCast]; exact_mod_cast this]; exact hGd
      · have := Nat.mod_add_div d q; rw [hd.2] at this; rw [mul_comm]; omega
    · intro k _ _; push_cast; rfl
  · intro k hk
    by_contra hne
    obtain ⟨h1, h2⟩ := hsupp _ hne
    apply hk
    have h1' : (0 : ℤ) < x + k * q := by exact_mod_cast h1
    have hk0 : 0 ≤ k := by
      by_contra hneg; replace hneg := not_le.mp hneg
      have : k * (q : ℤ) ≤ -(q : ℤ) := by nlinarith
      omega
    have h2' : (x + k * q).toNat ≤ N := Nat.le_floor (by
      rw [show (((x + k * q).toNat : ℕ) : ℝ) = ((x + k * q : ℤ) : ℝ) by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg h1'.le]]
      push_cast; exact h2)
    have hkN : k ≤ N := by
      have : k ≤ k * q := by nlinarith
      omega
    simp only [Finset.mem_image, Finset.mem_range]
    exact ⟨k.toNat, by omega, Int.toNat_of_nonneg hk0⟩

lemma innerD_split (a : ℤ) (D : ℝ) (g : (Fin 5 → ℝ) → ℂ) (c n r s : ℕ)
    (hq : 0 < s * c) (hrq : Nat.Coprime r (s * c))
    (hsupp : ∀ t : ℝ, g ![(c : ℝ), t, n, r, s] ≠ 0 → 0 < t ∧ t ≤ 2 * D) :
    innerD a D g c n r s =
      ∑ x ∈ (Finset.range (s * c)).filter (fun x => Nat.Coprime x (s * c)),
        eAdd ((a : ℝ) * n * (invMod (r * x) (s * c) : ℝ) / ((s : ℝ) * c)) *
          ∑' k : ℤ, g ![(c : ℝ), (x + k * ((s * c : ℕ) : ℝ)), n, r, s] := by
  unfold innerD
  set q := s * c
  set E : ℕ → ℂ := fun x => eAdd ((a : ℝ) * n * (invMod (r * x) q : ℝ) / ((s : ℝ) * c))
  set G : ℝ → ℂ := fun t => g ![(c : ℝ), t, n, r, s]
  have hE : ∀ d, E d = E (d % q) := by
    intro d; simp only [E]
    rw [show invMod (r * d) q = invMod (r * (d % q)) q by
      unfold invMod; congr 2; push_cast; rw [ZMod.natCast_mod]]
  have hcop : ∀ d, Nat.Coprime (1 * r * d) q ↔ Nat.Coprime (d % q) q := by
    intro d
    rw [one_mul, Nat.coprime_mul_iff_left, ZMod.coprime_mod_iff_coprime]
    exact ⟨fun h => h.2, fun h => ⟨hrq, h⟩⟩
  rw [Finset.sum_filter, Finset.sum_filter]
  simp_rw [hcop]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun d => d % q) (t := Finset.range q)
    (fun d _ => Finset.mem_range.mpr (Nat.mod_lt d hq))]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← fiber G D hsupp q x hq (Finset.mem_range.mp hx), Finset.mul_sum]
  split_ifs with hx'
  · refine Finset.sum_congr rfl fun d hd => ?_
    rw [(Finset.mem_filter.mp hd).2, if_pos hx', mul_comm]
    have := hE d; rw [(Finset.mem_filter.mp hd).2] at this; exact congrArg (· * G d) this
  · refine Finset.sum_eq_zero fun d hd => ?_
    rw [(Finset.mem_filter.mp hd).2, if_neg hx']

lemma dw_eq (g : (Fin 5 → ℝ) → ℂ) (sgn : ℤ) (c m n r s : ℕ) :
    dualWeight g sgn c m n r s =
      K (fun t => g ![(c : ℝ), t, n, r, s]) ((s : ℝ) * c) ((sgn : ℝ) * m) := by
  unfold dualWeight K; push_cast; rfl

end CP

open CP in
/-- `innerD_hasSum` with `mTerm` unfolded. -/
theorem innerD_hasSum_aux (a : ℤ) (D : ℝ) (g : (Fin 5 → ℝ) → ℂ) (c n r s : ℕ)
    (hc : 0 < c) (hs : 0 < s) (hrq : Nat.Coprime r (s * c))
    (hG : ContDiff ℝ 2 (fun t : ℝ => g ![(c : ℝ), t, n, r, s]))
    (hGc : HasCompactSupport (fun t : ℝ => g ![(c : ℝ), t, n, r, s]))
    (hsupp : ∀ t : ℝ, g ![(c : ℝ), t, n, r, s] ≠ 0 → 0 < t ∧ t ≤ 2 * D)
    (hsum : Summable (fun m : ℕ =>
      ‖dualWeight g 1 c m n r s‖ + ‖dualWeight g (-1) c m n r s‖)) :
    HasSum (fun m : ℕ => ∑ sgn ∈ ({1, -1} : Finset ℤ),
    dualWeight g sgn c (m + 1) n r s *
      kloosterman (((m + 1) * invMod r (s * c) : ℕ) : ℤ) (sgn * a * n) (s * c))
      (innerD a D g c n r s - zeroC a g c n r s) := by
  have hq : 0 < s * c := Nat.mul_pos hs hc
  have : NeZero (s * c) := ⟨hq.ne'⟩
  set G : ℝ → ℂ := fun t => g ![(c : ℝ), t, n, r, s] with hGdef
  have hQ : (0 : ℝ) < (s : ℝ) * c := by positivity
  set K' := K G ((s : ℝ) * c)
  have hK : Summable fun h : ℤ => ‖K' h‖ := by
    apply Summable.of_nat_of_neg
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hsum
      have : K' ((m : ℤ) : ℝ) = dualWeight g 1 c m n r s := by
        rw [dw_eq]; simp [K', G]
      rw [this]; exact le_add_of_nonneg_right (norm_nonneg _)
    · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hsum
      have : K' ((-(m : ℤ) : ℤ) : ℝ) = dualWeight g (-1) c m n r s := by
        rw [dw_eq]; simp [K', G]
      rw [this]; exact le_add_of_nonneg_left (norm_nonneg _)
  set E : ℕ → ℂ := fun x => eAdd ((a : ℝ) * n * (invMod (r * x) (s * c) : ℝ) / ((s : ℝ) * c))
  set U := (Finset.range (s * c)).filter (fun x => Nat.Coprime x (s * c))
  set F : ℤ → ℂ := fun h => ∑ x ∈ U, E x * (K' h * eAdd (h * x / ((s : ℝ) * c)))
  have hF : HasSum F (innerD a D g c n r s) := by
    rw [innerD_split a D g c n r s hq hrq hsupp]
    refine hasSum_sum fun x _ => (HasSum.mul_left (E x) ?_)
    have := poisson G _ hQ hG.continuous hGc hK x
    push_cast; exact this
  have hFv : ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) → ∀ m : ℕ, F (sgn * m) =
      dualWeight g sgn c m n r s *
        kloosterman ((m * invMod r (s * c) : ℕ) : ℤ) (sgn * a * n) (s * c) := by
    intro sgn hsgn m
    rw [mul_assoc sgn a, ← T_eq (s * c) r hrq (a * n) sgn hsgn m, Finset.mul_sum, dw_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [E, K']
    rw [mul_left_comm, ← Kl.eAdd_add]
    congr 2
    · push_cast; ring
    · push_cast; field_simp
  have h2 := (hasSum_nat_add_iff' 1).mpr hF.nat_add_neg
  have h0 : F 0 = zeroC a g c n r s := by
    have := hFv 1 (Or.inl rfl) 0
    simp only [Nat.cast_zero, mul_zero, zero_mul] at this
    rw [this, zeroC, dw_eq, dw_eq]; simp
  simp only [Finset.sum_range_one, Nat.cast_zero, neg_zero, h0] at h2
  rw [show innerD a D g c n r s + zeroC a g c n r s - (zeroC a g c n r s + zeroC a g c n r s)
    = innerD a D g c n r s - zeroC a g c n r s by ring] at h2
  refine h2.congr_fun fun m => ?_
  rw [Finset.sum_pair (by norm_num)]
  have e1 := hFv 1 (Or.inl rfl) (m + 1)
  have e2 := hFv (-1) (Or.inr rfl) (m + 1)
  rw [one_mul] at e1; rw [neg_one_mul] at e2
  rw [e1, e2]
end Compl
end Goldbach1745928.V7.Spectral
