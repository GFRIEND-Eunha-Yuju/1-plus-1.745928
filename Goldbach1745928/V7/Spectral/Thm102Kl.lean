import Goldbach1745928.V7.Spectral.Geometry
import Goldbach1745928.V7.Spectral.CompPoissonAux

/-!
# Theorem 10.2, leaf: Kloosterman sums for the cusp pair `(∞, 1/s)` of `Γ₀(rs)` (owner: yuju)

For `(r,s) = 1` and the scaling matrices `σ_∞ = 1`, `σ_{1/s} = sigmaCusp r s`:
* the moduli are `γ = c s √r` with `c ≥ 1`, `(c, r) = 1` (`mem_modulusSet_cusp`);
* `S_{∞,1/s}(m, n; c s √r) = e(n s̄/r) S(m r̄, n; sc)` with `s̄ = s⁻¹ mod r`,
  `r̄ = r⁻¹ mod sc` (`kloostermanSum_cusp`; Lichtman §10, first display of the proof of
  Theorems 10.1–10.2).

Parametrization: `h = (α β; γ' δ) ∈ Γ₀(rs)` gives `hσ = (√r(α+βs), β/√r; √r(γ'+sδ), δ/√r)`;
with lower-left entry `cs√r` the double coset representatives are
`(√r·v̄, v/√r)` for `v ∈ [0, rcs)`, `v ≡ c (mod r)`, `(v, cs) = 1`, `v̄ = v⁻¹ mod cs`.
-/

noncomputable section
open Complex Finset
namespace Goldbach1745928.V7.Spectral
namespace KlCusp

lemma ent_mul' (g h : SL2R) (i j : Fin 2) :
    ent (g * h) i j = ent g i 0 * ent h 0 j + ent g i 1 * ent h 1 j := by
  simp [ent, Matrix.mul_apply, Fin.sum_univ_two]

lemma ent_sigmaCusp' {r : ℕ} (s : ℕ) (hr : 0 < r) :
    ent (sigmaCusp r s) 0 0 = Real.sqrt r ∧ ent (sigmaCusp r s) 0 1 = 0 ∧
    ent (sigmaCusp r s) 1 0 = s * Real.sqrt r ∧ ent (sigmaCusp r s) 1 1 = 1 / Real.sqrt r := by
  simp [sigmaCusp, hr, ent]

lemma ent_hσ (h : SL2R) {r : ℕ} (s : ℕ) (hr : 0 < r) :
    ent (1⁻¹ * h * sigmaCusp r s) 0 0 = Real.sqrt r * (ent h 0 0 + s * ent h 0 1) ∧
    ent (1⁻¹ * h * sigmaCusp r s) 1 0 = Real.sqrt r * (ent h 1 0 + s * ent h 1 1) ∧
    ent (1⁻¹ * h * sigmaCusp r s) 1 1 = ent h 1 1 / Real.sqrt r := by
  obtain ⟨e00, e01, e10, e11⟩ := ent_sigmaCusp' s hr
  simp only [inv_one, one_mul, ent_mul', e00, e01, e10, e11]
  refine ⟨by ring, by ring, by ring⟩

/-- Residues `v ∈ [0, rcs)` with `v ≡ c (mod r)`, `(v, cs) = 1`. -/
def reps (r s c : ℕ) : Finset ℕ :=
  (Finset.range (r * (s * c))).filter (fun v => v % r = c % r ∧ Nat.Coprime v (s * c))

/-- The representative pair attached to `v`. -/
def repPair (r s c v : ℕ) : ℝ × ℝ :=
  (Real.sqrt r * (invMod v (s * c) : ℝ), (v : ℝ) / Real.sqrt r)

lemma unit_iff {Q x : ℕ} : Nat.Coprime x Q ↔ IsUnit (x : ZMod Q) :=
  (ZMod.isUnit_iff_coprime x Q).symm

lemma coprime_invMod {Q x : ℕ} (hQ : 0 < Q) (h : Nat.Coprime x Q) :
    Nat.Coprime (invMod x Q) Q :=
  unit_iff.mpr (IsUnit.of_mul_eq_one_right (x : ZMod Q) (Kl.inv_mul Q x hQ h))

lemma coprime_mod {a Q : ℕ} (h : Nat.Coprime a Q) : Nat.Coprime (a % Q) Q := by
  unfold Nat.Coprime at *; rw [← Nat.gcd_rec, Nat.gcd_comm]; exact h

/-- Arithmetic core: the sum over `reps` is `e(n s̄/r) S(m r̄, n; sc)`. -/
lemma sum_reps (r s c : ℕ) (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) (hrs : Nat.Coprime r s)
    (hcr : Nat.Coprime c r) (m n : ℤ) :
    ∑ v ∈ reps r s c,
        eAdd (((m * r * (invMod v (s * c) : ℕ) + n * v : ℤ) : ℝ) / ((r * (s * c) : ℕ) : ℝ)) =
      eAdd (((n * (invMod s r : ℕ) : ℤ) : ℝ) / r) *
        kloosterman (m * (invMod r (s * c) : ℕ)) n (s * c) := by
  set Q := s * c with hQdef
  have hQ : 0 < Q := Nat.mul_pos hs hc
  have : NeZero Q := ⟨hQ.ne'⟩
  have : NeZero r := ⟨hr.ne'⟩
  have hrQ : Nat.Coprime r Q := Nat.Coprime.mul_right hrs hcr.symm
  have hrr : (r : ZMod Q) * (invMod r Q : ℕ) = 1 := Kl.inv_mul Q r hQ hrQ
  have hss : (s : ZMod r) * (invMod s r : ℕ) = 1 := Kl.inv_mul r s hr hrs.symm
  unfold kloosterman
  rw [Finset.mul_sum]
  refine Finset.sum_bij (fun v _ => (r * invMod v Q) % Q) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [reps, Finset.mem_filter, Finset.mem_range] at hv
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.mod_lt _ hQ, coprime_mod (Nat.Coprime.mul_left hrQ (coprime_invMod hQ hv.2.2))⟩
  · intro v1 hv1 v2 hv2 h
    simp only [reps, Finset.mem_filter, Finset.mem_range] at hv1 hv2
    have h' : ((r * invMod v1 Q : ℕ) : ZMod Q) = ((r * invMod v2 Q : ℕ) : ZMod Q) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr h
    have e1 := Kl.inv_mul Q v1 hQ hv1.2.2
    have e2 := Kl.inv_mul Q v2 hQ hv2.2.2
    push_cast at h'
    have hi : ((invMod v1 Q : ℕ) : ZMod Q) = (invMod v2 Q : ℕ) := by
      linear_combination ((invMod r Q : ℕ) : ZMod Q) * h' -
        ((invMod v1 Q : ℕ) : ZMod Q) * hrr + ((invMod v2 Q : ℕ) : ZMod Q) * hrr
    have hQeq : (v1 : ZMod Q) = v2 := by
      linear_combination (-(v1 : ZMod Q)) * e2 + (v2 : ZMod Q) * e1 -
        ((v1 : ZMod Q) * v2) * hi
    have hm1 : v1 ≡ v2 [MOD Q] := (ZMod.natCast_eq_natCast_iff _ _ _).mp hQeq
    have hm2 : v1 ≡ v2 [MOD r] := hv1.2.1.trans hv2.2.1.symm
    have hm := (Nat.modEq_and_modEq_iff_modEq_mul hrQ).mp ⟨hm2, hm1⟩
    unfold Nat.ModEq at hm
    rwa [Nat.mod_eq_of_lt hv1.1, Nat.mod_eq_of_lt hv2.1] at hm
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    set v := (Nat.chineseRemainder hrQ c (r * invMod x Q)).1
    have hvr : v ≡ c [MOD r] := (Nat.chineseRemainder hrQ c (r * invMod x Q)).2.1
    have hvQ : v ≡ r * invMod x Q [MOD Q] := (Nat.chineseRemainder hrQ c (r * invMod x Q)).2.2
    have hlt : v < r * Q := Nat.chineseRemainder_lt_mul hrQ c (r * invMod x Q) hr.ne' hQ.ne'
    have hvZ : (v : ZMod Q) = r * (invMod x Q : ℕ) := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr hvQ]; push_cast; ring
    have hxx := Kl.inv_mul Q x hQ hx.2
    have hvcop : Nat.Coprime v Q := by
      rw [unit_iff, hvZ]
      exact (unit_iff.mp hrQ).mul (unit_iff.mp (coprime_invMod hQ hx.2))
    refine ⟨v, ?_, ?_⟩
    · simp only [reps, Finset.mem_filter, Finset.mem_range]
      exact ⟨hlt, hvr, hvcop⟩
    · have hvv := Kl.inv_mul Q v hQ hvcop
      have key : ((r * invMod v Q : ℕ) : ZMod Q) = (x : ZMod Q) := by
        push_cast
        linear_combination (-((r : ZMod Q) * ((invMod v Q : ℕ) : ZMod Q))) * hxx +
          (x : ZMod Q) * hvv - ((x : ZMod Q) * ((invMod v Q : ℕ) : ZMod Q)) * hvZ
      have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp key
      rw [Nat.mod_eq_of_lt hx.1] at this
      exact this
  · intro v hv
    simp only [reps, Finset.mem_filter, Finset.mem_range] at hv
    set x := (r * invMod v Q) % Q with hxdef
    set vb := invMod v Q
    set xb := invMod x Q
    set rb := invMod r Q
    set sb := invMod s r
    have hxcop : Nat.Coprime x Q :=
      coprime_mod (Nat.Coprime.mul_left hrQ (coprime_invMod hQ hv.2.2))
    have hvv := Kl.inv_mul Q v hQ hv.2.2
    have hxx := Kl.inv_mul Q x hQ hxcop
    have hxZ : (x : ZMod Q) = r * vb := by rw [hxdef, ZMod.natCast_mod]; push_cast; ring
    have hvc : (v : ZMod r) = c := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hv.2.1
    have hr' : (r : ℝ) ≠ 0 := by positivity
    have hQ' : (Q : ℝ) ≠ 0 := by positivity
    rw [← Kl.eAdd_add]
    have e : ((n * (sb : ℕ) : ℤ) : ℝ) / r +
        ((((m * (rb : ℕ) : ℤ) : ℝ) * (x : ℝ) + (n : ℝ) * (xb : ℝ)) / Q) =
        ((n * sb * Q + r * (m * rb * x + n * xb) : ℤ) : ℝ) / ((r * Q : ℕ) : ℝ) := by
      push_cast; field_simp
    rw [e]
    refine Compl.CP.eAdd_congr (r * Q) (Nat.mul_pos hr hQ) _ _ ?_
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
    have hcopZ : IsCoprime (r : ℤ) (Q : ℤ) := Nat.isCoprime_iff_coprime.mpr hrQ
    push_cast
    refine hcopZ.mul_dvd ?_ ?_
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_self, hQdef]
      push_cast
      linear_combination (↑n * ↑c : ZMod r) * hss - (n : ZMod r) * hvc
    · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_self]
      linear_combination ((m : ZMod Q) * x) * hrr + (m : ZMod Q) * hxZ +
        (n : ZMod Q) * (-((r : ZMod Q) * xb) * hvv + (v : ZMod Q) * hxx -
          ((v : ZMod Q) * xb) * hxZ)

/-- From `v ∈ reps r s c`, an element `h ∈ Γ₀(rs)` with `hσ = (√r v̄, *; cs√r, v/√r)`. -/
lemma exists_h {r s c v : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) (hv : v ∈ reps r s c) :
    ∃ h : SL2R, InGamma0 (r * s) h ∧
      ent (1⁻¹ * h * sigmaCusp r s) 1 0 = c * s * Real.sqrt r ∧
      ent (1⁻¹ * h * sigmaCusp r s) 0 0 = Real.sqrt r * (invMod v (s * c) : ℕ) ∧
      ent (1⁻¹ * h * sigmaCusp r s) 1 1 = (v : ℝ) / Real.sqrt r := by
  simp only [reps, Finset.mem_filter, Finset.mem_range] at hv
  set Q := s * c with hQdef
  have hQ : 0 < Q := Nat.mul_pos hs hc
  set u := invMod v Q
  have huv : ((u * v : ℕ) : ZMod Q) = ((1 : ℕ) : ZMod Q) := by
    push_cast; rw [mul_comm]; exact Kl.inv_mul Q v hQ hv.2.2
  obtain ⟨t, ht⟩ : (Q : ℤ) ∣ ((u * v : ℕ) : ℤ) - 1 := by
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (1 : ℤ) ((u * v : ℕ) : ℤ) Q).mp
      (by push_cast at huv ⊢; exact huv.symm)
    exact this
  obtain ⟨k, hk⟩ : (r : ℤ) ∣ (c : ℤ) - v := by
    have : (v : ℤ) ≡ c [ZMOD r] := by exact_mod_cast hv.2.1
    exact this.dvd
  set α : ℤ := (u : ℤ) - t * s
  set β : ℤ := t
  set g : ℤ := (s : ℤ) * ((c : ℤ) - (v : ℤ))
  set δ : ℤ := (v : ℤ)
  have hdet : α * δ - β * g = 1 := by
    simp only [α, β, g, δ]
    have : ((u : ℤ) * v) - 1 = Q * t := by push_cast at ht ⊢; linarith
    rw [hQdef] at this; push_cast at this; linear_combination this
  have hdetR : ((α : ℝ) * δ - β * g) = 1 := by exact_mod_cast hdet
  let h : SL2R := ⟨!![(α : ℝ), β; g, δ], by rw [Matrix.det_fin_two_of]; exact hdetR⟩
  have e00 : ent h 0 0 = α := rfl
  have e01 : ent h 0 1 = β := rfl
  have e10 : ent h 1 0 = g := rfl
  have e11 : ent h 1 1 = δ := rfl
  obtain ⟨p00, p10, p11⟩ := ent_hσ h s hr
  refine ⟨h, ⟨!![α, β; g, δ], ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> rfl
  · simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.empty_val', Matrix.cons_val_fin_one, g]
    rw [hk]; exact ⟨k, by push_cast; ring⟩
  · rw [p10, e10, e11]; simp only [g, δ]; push_cast; ring
  · rw [p00, e00, e01]; simp only [α, β]; push_cast; ring
  · rw [p11, e11]; simp [δ]

lemma gamma0_ints {q : ℕ} {h : SL2R} (hh : InGamma0 q h) :
    ∃ α β g δ : ℤ, ent h 0 0 = α ∧ ent h 0 1 = β ∧ ent h 1 0 = g ∧ ent h 1 1 = δ ∧
      (q : ℤ) ∣ g ∧ α * δ - β * g = 1 := by
  obtain ⟨M, hM, hq⟩ := hh
  refine ⟨M 0 0, M 0 1, M 1 0, M 1 1, hM 0 0, hM 0 1, hM 1 0, hM 1 1, hq, ?_⟩
  have := ent_det h
  rw [hM 0 0, hM 0 1, hM 1 0, hM 1 1] at this
  exact_mod_cast this

/-- Arithmetic of an element with lower-left entry `cs√r` of `Γ₀(rs) σ_{1/s}`. -/
lemma lower_facts {r s : ℕ} (hr : 0 < r) (hs0 : 0 < s) {h : SL2R} (hh : InGamma0 (r * s) h) {c : ℤ}
    (h10 : ent (1⁻¹ * h * sigmaCusp r s) 1 0 = c * s * Real.sqrt r) :
    ∃ α β δ : ℤ, ent (1⁻¹ * h * sigmaCusp r s) 0 0 = Real.sqrt r * ((α + β * s : ℤ) : ℝ) ∧
      ent (1⁻¹ * h * sigmaCusp r s) 1 1 = (δ : ℝ) / Real.sqrt r ∧
      (r : ℤ) ∣ c - δ ∧ (α + β * s) * δ = 1 + β * (s * c) := by
  obtain ⟨α, β, g, δ, e00, e01, e10, e11, hdvd, hdet⟩ := gamma0_ints hh
  obtain ⟨p00, p10, p11⟩ := ent_hσ h s hr
  have hsr : Real.sqrt (r : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (by exact_mod_cast hr)
  have hgc : g + s * δ = c * s := by
    rw [p10, e10, e11] at h10
    have : (g : ℝ) + s * δ = c * s :=
      mul_left_cancel₀ hsr (h10.trans (by ring))
    exact_mod_cast this
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨α, β, δ, by rw [p00, e00, e01]; push_cast; ring, by rw [p11, e11], ⟨k, ?_⟩, ?_⟩
  · have hs : (s : ℤ) * (c - δ - r * k) = 0 := by push_cast at hk; linear_combination -hgc + hk
    rcases mul_eq_zero.mp hs with h0 | h0
    · exact absurd h0 (by exact_mod_cast hs0.ne')
    · linarith
  · linear_combination hdet + β * hgc

lemma sqrt_facts {r : ℕ} (hr : 0 < r) :
    0 < Real.sqrt (r : ℝ) ∧ Real.sqrt (r : ℝ) * Real.sqrt r = r :=
  ⟨Real.sqrt_pos.mpr (by exact_mod_cast hr), Real.mul_self_sqrt (Nat.cast_nonneg r)⟩

/-- Double coset representatives of `(∞, 1/s)` with modulus `cs√r`. -/
theorem doubleCosetReps_cusp {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) :
    doubleCosetReps (r * s) 1 (sigmaCusp r s) (c * s * Real.sqrt r) =
      ((reps r s c).image (repPair r s c) : Set (ℝ × ℝ)) := by
  obtain ⟨hsr, hsq⟩ := sqrt_facts hr
  have hQ : 0 < s * c := Nat.mul_pos hs hc
  ext p
  simp only [doubleCosetReps, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image,
    Finset.mem_coe]
  constructor
  · rintro ⟨h0, h1, h2, h3, h, hh, e10, e00, e11⟩
    obtain ⟨α, β, δ, f00, f11, hdv, hmul⟩ :=
      lower_facts hr hs hh (c := (c : ℤ)) (by rw [e10]; push_cast; ring)
    set a : ℤ := α + β * s
    rw [f00] at e00; rw [f11] at e11
    have ha0 : 0 ≤ a := by
      have : (0 : ℝ) ≤ a := by
        by_contra hneg; push Not at hneg
        have := mul_neg_of_pos_of_neg hsr hneg; linarith
      exact_mod_cast this
    have haQ : a < s * c := by
      have : (a : ℝ) < s * c := by
        by_contra hge; push Not at hge
        have : Real.sqrt r * (s * c) ≤ Real.sqrt r * a := mul_le_mul_of_nonneg_left hge hsr.le
        nlinarith
      exact_mod_cast this
    have hδ0 : 0 ≤ δ := by
      have : (0 : ℝ) ≤ δ := by
        have := div_nonneg_iff.mp (e11 ▸ h2)
        rcases this with ⟨h, -⟩ | ⟨-, h⟩
        · exact h
        · linarith
      exact_mod_cast this
    have hδQ : δ < r * (s * c) := by
      have h3' : (δ : ℝ) / Real.sqrt r < c * s * Real.sqrt r := e11 ▸ h3
      rw [div_lt_iff₀ hsr] at h3'
      have : (δ : ℝ) < r * (s * c) := by nlinarith
      exact_mod_cast this
    obtain ⟨v, rfl⟩ : ∃ v : ℕ, δ = v := ⟨δ.toNat, (Int.toNat_of_nonneg hδ0).symm⟩
    obtain ⟨a', ha'⟩ : ∃ a' : ℕ, a = a' := ⟨a.toNat, (Int.toNat_of_nonneg ha0).symm⟩
    have hcop : Nat.Coprime v (s * c) := by
      rw [← Nat.isCoprime_iff_coprime]
      exact ⟨a, -β, by push_cast; linear_combination hmul⟩
    refine ⟨v, ?_, ?_⟩
    · simp only [reps, Finset.mem_filter, Finset.mem_range]
      refine ⟨by exact_mod_cast hδQ, ?_, hcop⟩
      exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdv)
    · have hinv : invMod v (s * c) = a' := by
        have h1 : ((v : ZMod (s * c)) * (a' : ZMod (s * c))) = 1 := by
          have : ((a * v : ℤ) : ZMod (s * c)) = ((1 + β * (s * c) : ℤ) : ZMod (s * c)) := by
            rw [hmul]
          have hz : ((s : ZMod (s * c)) * c) = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
          push_cast at this
          rw [hz, mul_zero, add_zero, ha'] at this
          push_cast at this; linear_combination this
        unfold invMod
        rw [ZMod.inv_eq_of_mul_eq_one _ _ _ h1, ZMod.val_cast_of_lt (by exact_mod_cast ha' ▸ haQ)]
      ext
      · simp only [repPair]; rw [← e00, hinv, ha']; push_cast; rfl
      · simp only [repPair]; rw [← e11]; push_cast; rfl
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨h, hh, e10, e00, e11⟩ := exists_h hr hs hc hv
    have hv' := hv
    simp only [reps, Finset.mem_filter, Finset.mem_range] at hv'
    have hu : invMod v (s * c) < s * c := Kl.invMod_lt _ _ hQ
    have hu' : ((invMod v (s * c) : ℕ) : ℝ) < s * c := by exact_mod_cast hu
    have hvl : (v : ℝ) < r * (s * c) := by exact_mod_cast hv'.1
    simp only [repPair]
    refine ⟨by positivity, ?_, by positivity, ?_, h, hh, e10, e00, e11⟩
    · nlinarith [mul_lt_mul_of_pos_left hu' hsr]
    · rw [div_lt_iff₀ hsr]; nlinarith

lemma reps_nonempty {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hcr : Nat.Coprime c r) : ∃ v, v ∈ reps r s c := by
  have hQ : 0 < s * c := Nat.mul_pos hs hc
  have hrQ : Nat.Coprime r (s * c) := Nat.Coprime.mul_right hrs hcr.symm
  set v := (Nat.chineseRemainder hrQ c 1).1
  have hvr : v ≡ c [MOD r] := (Nat.chineseRemainder hrQ c 1).2.1
  have hvQ : v ≡ 1 [MOD s * c] := (Nat.chineseRemainder hrQ c 1).2.2
  refine ⟨v, ?_⟩
  simp only [reps, Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.chineseRemainder_lt_mul hrQ c 1 hr.ne' hQ.ne', hvr, ?_⟩
  rw [unit_iff, (ZMod.natCast_eq_natCast_iff _ _ _).mpr hvQ, Nat.cast_one]
  exact isUnit_one

/-- The moduli of the cusp pair `(∞, 1/s)` of `Γ₀(rs)`: `γ = cs√r`, `c ≥ 1`, `(c,r) = 1`. -/
theorem mem_modulusSet_cusp {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : Nat.Coprime r s)
    (γ : ℝ) : γ ∈ modulusSet (r * s) 1 (sigmaCusp r s) ↔
      ∃ c : ℕ, 0 < c ∧ Nat.Coprime c r ∧ γ = c * s * Real.sqrt r := by
  obtain ⟨hsr, -⟩ := sqrt_facts hr
  constructor
  · rintro ⟨hγ, h, hh, e10⟩
    obtain ⟨α, β, g, δ, -, -, f10, f11, ⟨k, hk⟩, hdet⟩ := gamma0_ints hh
    obtain ⟨-, p10, -⟩ := ent_hσ h s hr
    rw [p10, f10, f11] at e10
    set c' : ℤ := r * k + δ
    have hγc : γ = c' * s * Real.sqrt r := by
      rw [← e10, hk]; simp only [c']; push_cast; ring
    have hc' : 0 < c' := by
      have : (0 : ℝ) < c' := by
        by_contra hneg; push Not at hneg
        have : (c' : ℝ) * s * Real.sqrt r ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hneg (by positivity))
            hsr.le
        linarith
      exact_mod_cast this
    obtain ⟨c, hc⟩ : ∃ c : ℕ, c' = c := ⟨c'.toNat, (Int.toNat_of_nonneg hc'.le).symm⟩
    refine ⟨c, by omega, ?_, by rw [hγc, hc]; push_cast; ring⟩
    rw [← Nat.isCoprime_iff_coprime, ← hc]
    refine ⟨α, -α * k - β * s * k, ?_⟩
    simp only [c']; rw [hk] at hdet; push_cast at hdet; linear_combination hdet
  · rintro ⟨c, hc, hcr, rfl⟩
    obtain ⟨v, hv⟩ := reps_nonempty hr hs hc hrs hcr
    obtain ⟨h, hh, e10, -, -⟩ := exists_h hr hs hc hv
    exact ⟨by positivity, h, hh, e10⟩

/-- **Kloosterman sums of `(∞, 1/s)`** (Lichtman §10):
`S_{∞,1/s}(m, n; cs√r) = e(n s̄/r) S(m r̄, n; sc)`. -/
theorem kloostermanSum_cusp {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c)
    (hrs : Nat.Coprime r s) (hcr : Nat.Coprime c r) (m n : ℤ) :
    kloostermanSum (r * s) 1 (sigmaCusp r s) m n (c * s * Real.sqrt r) =
      eAdd (((n * (invMod s r : ℕ) : ℤ) : ℝ) / r) *
        kloosterman (m * (invMod r (s * c) : ℕ)) n (s * c) := by
  obtain ⟨hsr, hsq⟩ := sqrt_facts hr
  unfold kloostermanSum
  rw [doubleCosetReps_cusp hr hs hc, finsum_mem_coe_finset, Finset.sum_image]
  · rw [← sum_reps r s c hr hs hc hrs hcr m n]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    simp only [repPair]
    have hc' : (c : ℝ) ≠ 0 := by positivity
    have hs' : (s : ℝ) ≠ 0 := by positivity
    have hr' : Real.sqrt (r : ℝ) ≠ 0 := hsr.ne'
    push_cast
    field_simp
    rw [Real.sq_sqrt (Nat.cast_nonneg r)]
    ring
  · intro v1 _ v2 _ h
    have := congrArg Prod.snd h
    simp only [repPair] at this
    exact_mod_cast (div_left_inj' hsr.ne').mp this

/-- The geometric side of Kuznetsov for `(∞, 1/s)` on `Γ₀(rs)` as a finite sum over `c`,
when `φ(4π√|mn|/(cs√r)) = 0` for `c > Cmax`. -/
theorem kloostermanSide_cusp {r s : ℕ} (hr : 0 < r) (hs : 0 < s) (hrs : Nat.Coprime r s)
    (m n : ℤ) (φ : ℝ → ℂ) (Cmax : ℕ)
    (hφ : ∀ c : ℕ, Cmax < c →
      φ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / (c * s * Real.sqrt r)) = 0) :
    kloostermanSide (r * s) 1 (sigmaCusp r s) m n φ =
      ∑ c ∈ (Finset.Icc 1 Cmax).filter (fun c => Nat.Coprime c r),
        (((1 : ℝ) / (c * s * Real.sqrt r) : ℝ) : ℂ) *
          (eAdd (((n * (invMod s r : ℕ) : ℤ) : ℝ) / r) *
            kloosterman (m * (invMod r (s * c) : ℕ)) n (s * c)) *
          φ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / (c * s * Real.sqrt r)) := by
  obtain ⟨hsr, -⟩ := sqrt_facts hr
  set P : ℕ → Prop := fun c => 0 < c ∧ Nat.Coprime c r
  have hinj : Function.Injective (fun c : ℕ => (c : ℝ) * s * Real.sqrt r) := by
    intro a b h
    have hne : (s : ℝ) * Real.sqrt r ≠ 0 := by positivity
    have : (a : ℝ) = b := by
      have h' : (a : ℝ) * (s * Real.sqrt r) = b * (s * Real.sqrt r) := by
        simp only at h; linarith [h]
      exact mul_right_cancel₀ hne h'
    exact_mod_cast this
  let e : {c : ℕ // P c} ≃ modulusSet (r * s) 1 (sigmaCusp r s) :=
    Equiv.ofBijective
      (fun c => ⟨(c.1 : ℝ) * s * Real.sqrt r,
        (mem_modulusSet_cusp hr hs hrs _).mpr ⟨c.1, c.2.1, c.2.2, rfl⟩⟩)
      ⟨fun a b h => Subtype.ext (hinj (congrArg Subtype.val h)), fun γ => by
        obtain ⟨c, hc, hcr, hγ⟩ := (mem_modulusSet_cusp hr hs hrs γ.1).mp γ.2
        exact ⟨⟨c, hc, hcr⟩, Subtype.ext hγ.symm⟩⟩
  unfold kloostermanSide
  rw [← e.tsum_eq]
  set F : ℕ → ℂ := fun c =>
    (((1 : ℝ) / (c * s * Real.sqrt r) : ℝ) : ℂ) *
      kloostermanSum (r * s) 1 (sigmaCusp r s) m n (c * s * Real.sqrt r) *
      φ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / (c * s * Real.sqrt r))
  have h1 : ∀ c : {c : ℕ // P c},
      (((1 : ℝ) / ((e c : ℝ)) : ℝ) : ℂ) * kloostermanSum (r * s) 1 (sigmaCusp r s) m n (e c) *
        φ (4 * Real.pi * Real.sqrt (|(m : ℝ) * n|) / (e c)) = F c := fun c => rfl
  simp_rw [h1]
  rw [show (∑' c : {c : ℕ // P c}, F c) = ∑' c : ({c | P c} : Set ℕ), F c from rfl,
    tsum_subtype {c | P c} F]
  rw [tsum_eq_sum (s := (Finset.Icc 1 Cmax).filter (fun c => Nat.Coprime c r))]
  · refine Finset.sum_congr rfl fun c hc => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hc
    have hP : P c := ⟨by omega, hc.2⟩
    rw [Set.indicator_of_mem (show c ∈ {c | P c} from hP)]
    simp only [F]
    rw [kloostermanSum_cusp hr hs (by omega) hrs hc.2]
  · intro c hc
    by_cases hP : P c
    · rw [Set.indicator_of_mem (show c ∈ {c | P c} from hP)]
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and] at hc
      have hlt : Cmax < c := by
        by_contra h; push Not at h; exact hc ⟨hP.1, h⟩ hP.2
      simp only [F, hφ c hlt, mul_zero]
    · exact Set.indicator_of_notMem (show c ∉ {c | P c} from hP) _

end KlCusp
end Goldbach1745928.V7.Spectral
