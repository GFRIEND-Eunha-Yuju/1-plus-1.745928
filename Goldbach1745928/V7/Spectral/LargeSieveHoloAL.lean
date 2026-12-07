import Goldbach1745928.V7.Spectral.LargeSieveWeil
import Goldbach1745928.V7.Spectral.LargeSieveCuspEnt

/-!
# Kloosterman sums at the cusp `1/s` of `Γ₀(rs)` (owner: spec1)

For `(r,s) = 1`, `σ = sigmaCusp r s` and `rs ∣ c`:
`S_{1/s,1/s}(m,n;c) = e((m-n)T/c) S_{∞∞}(m,n;c)` with `T = y s c/(rs)`, `r ∣ sy + 1`.
The double coset representatives are the shifts `(a + T, d - T) mod c` of the classical ones.
-/

noncomputable section
open Finset
namespace Goldbach1745928.V7.Spectral
namespace HoloAL

lemma eAdd_intCast (k : ℤ) : eAdd k = 1 := by
  unfold eAdd
  rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = k * (2 * Real.pi * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma bezout {r s : ℕ} (hrs : Nat.Coprime r s) : ∃ y w : ℤ, (s : ℤ) * y + 1 = r * w := by
  have h := Int.gcd_eq_gcd_ab r s
  have h1 : Int.gcd (r : ℤ) (s : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hrs
  refine ⟨-Int.gcdB r s, Int.gcdA r s, ?_⟩
  rw [h1] at h; push_cast at h; linarith

/-- Forward arithmetic: the shifted diagonal of `σ⁻¹hσ` is a classical pair mod `c`. -/
lemma fwd_arith {r s : ℕ} (hr : 0 < r) (hs : 0 < s) {c c' y w T A B C D k : ℤ}
    (hc : c = r * s * c') (hT : T = y * s * c') (hsy : (s : ℤ) * y + 1 = r * w)
    (hC : C = r * s * k) (hdet : A * D - B * C = 1)
    (hcc : c = r * (C + s * (D - A) - s ^ 2 * B)) :
    c ∣ (A + s * B - T) * (D - s * B + T) - 1 := by
  have hrs : (r : ℤ) * s ≠ 0 := by positivity
  have hc' : c' = r * k + D - A - s * B := by
    apply mul_left_cancel₀ hrs
    linear_combination -hc + hcc + (r : ℤ) * hC
  subst hc hT hC hc'
  exact ⟨B * w + y * k - y * w * (r * k + D - A - s * B), by
    linear_combination hdet + s * (r * k + D - A - s * B) * (B - y * (r * k + D - A - s * B)) * hsy⟩

/-- Backward arithmetic: a shifted classical pair is the diagonal of some `σ⁻¹hσ`. -/
lemma bwd_arith {r s : ℕ} {c c' y w T a' d' k' i j a d : ℤ}
    (hc : c = r * s * c') (hT : T = y * s * c') (hsy : (s : ℤ) * y + 1 = r * w)
    (hk : a' * d' = 1 + c * k') (ha : a = a' + T - c * i) (hd : d = d' - T + c * j) :
    ∃ A B C D : ℤ, A * D - B * C = 1 ∧ (r * s : ℤ) ∣ C ∧ A + s * B = a ∧ D - s * B = d ∧
      r * (C + s * (D - A) - s ^ 2 * B) = c := by
  set B : ℤ := r * k' + y * (d' - a') - y * T + r * ((a' + T) * j - i * (d' - T) - c * i * j)
  set q : ℤ := c' * w + T * w - (d' - a') * w - s * c' * (i + j) - s * k' -
    s * ((a' + T) * j - i * (d' - T) - c * i * j)
  have h1 : a * d - 1 = B * s * c' := by
    subst ha hd hc hT; simp only [B]; linear_combination hk
  have h2 : r * q = c' - (d - a) - s * B := by
    subst ha hd hc hT; simp only [B, q]
    linear_combination (d' - a' - c' * (1 + y * s)) * hsy
  refine ⟨a - s * B, B, s * (r * q), d + s * B, ?_, ⟨q, by ring⟩, by ring, by ring, ?_⟩
  · linear_combination h1 - s * B * h2
  · rw [hc]; linear_combination r * s * h2

lemma gamma0_ints {q : ℕ} {h : SL2R} (hh : InGamma0 q h) :
    ∃ α β g δ : ℤ, ent h 0 0 = α ∧ ent h 0 1 = β ∧ ent h 1 0 = g ∧ ent h 1 1 = δ ∧
      (q : ℤ) ∣ g ∧ α * δ - β * g = 1 := by
  obtain ⟨M, hM, hq⟩ := hh
  refine ⟨M 0 0, M 0 1, M 1 0, M 1 1, hM 0 0, hM 0 1, hM 1 0, hM 1 1, hq, ?_⟩
  have := ent_det h
  rw [hM 0 0, hM 0 1, hM 1 0, hM 1 1] at this
  exact_mod_cast this

/-- The shift `(a, d) ↦ ((a + T) mod c, (d - T) mod c)`. -/
def shiftPair (c : ℕ) (T : ℤ) (p : ℕ × ℕ) : ℝ × ℝ :=
  (((((p.1 : ℤ) + T) % (c : ℤ) : ℤ) : ℝ), ((((p.2 : ℤ) - T) % (c : ℤ) : ℤ) : ℝ))

lemma mem_infReps {c : ℕ} {p : ℕ × ℕ} (hp : p ∈ infReps c) :
    p.1 < c ∧ p.2 < c ∧ ∃ k : ℤ, (p.1 : ℤ) * p.2 = 1 + c * k := by
  simp only [infReps, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  refine ⟨hp.1.1, hp.1.2, ?_⟩
  have hmodZ : ((p.1 * p.2 : ℕ) : ℤ) % c = 1 % c := by exact_mod_cast hp.2
  obtain ⟨k, hk⟩ := (show Int.ModEq c ((p.1 * p.2 : ℕ) : ℤ) 1 from hmodZ).symm.dvd
  exact ⟨k, by push_cast at hk; linarith⟩

lemma shiftPair_injOn {c : ℕ} (T : ℤ) :
    Set.InjOn (shiftPair c T) (infReps c : Set (ℕ × ℕ)) := by
  rintro ⟨a1, d1⟩ h1 ⟨a2, d2⟩ h2 he
  obtain ⟨ha1, hd1, -⟩ := mem_infReps h1
  obtain ⟨ha2, hd2, -⟩ := mem_infReps h2
  simp only [shiftPair, Prod.mk.injEq, Int.cast_inj] at he
  have e1 : Int.ModEq c a1 a2 := Int.ModEq.add_right_cancel' T he.1
  have e2 : Int.ModEq c d1 d2 := by
    simpa using Int.ModEq.add_right T (show Int.ModEq c ((d1 : ℤ) - T) ((d2 : ℤ) - T) from he.2)
  unfold Int.ModEq at e1 e2
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha1),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast ha2)] at e1
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hd1),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hd2)] at e2
  simp only [Prod.mk.injEq]
  exact ⟨by exact_mod_cast e1, by exact_mod_cast e2⟩

/-- `(⊇)`: every shifted classical pair is a double coset representative. -/
lemma shiftPair_mem {r s c : ℕ} (hr : 0 < r) (hc : 0 < c) {c' y w T : ℤ}
    (hcc : (c : ℤ) = r * s * c') (hT : T = y * s * c') (hsy : (s : ℤ) * y + 1 = r * w)
    {p : ℕ × ℕ} (hp : p ∈ infReps c) :
    shiftPair c T p ∈ doubleCosetReps (r * s) (sigmaCusp r s) (sigmaCusp r s) c := by
  obtain ⟨-, -, k', hk'⟩ := mem_infReps hp
  have hcZ : (0 : ℤ) < c := by exact_mod_cast hc
  obtain ⟨A, B, C, D, hdet, hdvd, hA, hD, hC⟩ :=
    bwd_arith (i := ((p.1 : ℤ) + T) / c) (j := -(((p.2 : ℤ) - T) / c))
      (a := ((p.1 : ℤ) + T) % c) (d := ((p.2 : ℤ) - T) % c) hcc hT hsy hk'
      (Int.emod_def _ _) (by rw [Int.emod_def]; ring)
  set h := intSL A B C D hdet
  obtain ⟨g00, g01, g10, g11⟩ := ent_intSL A B C D hdet
  obtain ⟨p00, p10, p11⟩ := ent_sigmaInv_conj r s hr h
  simp only [shiftPair, doubleCosetReps, Set.mem_ofPred_eq]
  refine ⟨by exact_mod_cast Int.emod_nonneg _ hcZ.ne', by exact_mod_cast Int.emod_lt_of_pos _ hcZ,
    by exact_mod_cast Int.emod_nonneg _ hcZ.ne', by exact_mod_cast Int.emod_lt_of_pos _ hcZ,
    h, inGamma0_intSL _ A B C D hdet (by exact_mod_cast hdvd), ?_, ?_, ?_⟩
  · rw [p10, g00, g01, g10, g11]; exact_mod_cast hC
  · rw [p00, g00, g01]; exact_mod_cast hA
  · rw [p11, g01, g11]; exact_mod_cast hD

/-- `(⊆)`: every double coset representative is a shifted classical pair. -/
lemma mem_shiftPair {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) {c' y w T : ℤ}
    (hcc : (c : ℤ) = r * s * c') (hT : T = y * s * c') (hsy : (s : ℤ) * y + 1 = r * w)
    {x : ℝ × ℝ} (hx : x ∈ doubleCosetReps (r * s) (sigmaCusp r s) (sigmaCusp r s) c) :
    ∃ p ∈ infReps c, shiftPair c T p = x := by
  obtain ⟨hx0, hxc, hz0, hzc, h, hh, e10, e00, e11⟩ := hx
  obtain ⟨A, B, C, D, f00, f01, f10, f11, ⟨k, hk⟩, hdet⟩ := gamma0_ints hh
  obtain ⟨p00, p10, p11⟩ := ent_sigmaInv_conj r s hr h
  rw [p10, f00, f01, f10, f11] at e10
  rw [p00, f00, f01] at e00
  rw [p11, f01, f11] at e11
  have hcZ : (0 : ℤ) < c := by exact_mod_cast hc
  have hcc' : (c : ℤ) = r * (C + s * (D - A) - s ^ 2 * B) := by
    have : ((c : ℤ) : ℝ) = ((r * (C + s * (D - A) - s ^ 2 * B) : ℤ) : ℝ) := by
      push_cast; rw [e10]
    exact_mod_cast this
  have hdv := fwd_arith hr hs hcc hT hsy (by push_cast at hk; linarith) hdet hcc'
  set X : ℤ := A + s * B
  set Z : ℤ := D - s * B
  have hX : x.1 = (X : ℝ) := by rw [← e00]; simp only [X]; push_cast; ring
  have hZ : x.2 = (Z : ℝ) := by rw [← e11]; simp only [Z]; push_cast; ring
  have hX0 : 0 ≤ X := by exact_mod_cast hX ▸ hx0
  have hXc : X < c := by exact_mod_cast hX ▸ hxc
  have hZ0 : 0 ≤ Z := by exact_mod_cast hZ ▸ hz0
  have hZc : Z < c := by exact_mod_cast hZ ▸ hzc
  have ha0 := Int.emod_nonneg (X - T) hcZ.ne'
  have hd0 := Int.emod_nonneg (Z + T) hcZ.ne'
  have hac := Int.emod_lt_of_pos (X - T) hcZ
  have hdc := Int.emod_lt_of_pos (Z + T) hcZ
  refine ⟨(((X - T) % c).toNat, ((Z + T) % c).toNat), ?_, ?_⟩
  · simp only [infReps, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hm : Int.ModEq c (((X - T) % c) * ((Z + T) % c)) 1 :=
      ((Int.mod_modEq _ _).mul (Int.mod_modEq _ _)).trans (Int.modEq_iff_dvd.mpr hdv).symm
    have : (((((X - T) % c).toNat * ((Z + T) % c).toNat : ℕ) : ℤ)) % c = ((1 : ℕ) : ℤ) % c := by
      push_cast; rw [Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hd0]; exact hm
    exact_mod_cast this
  · have e1 : ((((X - T) % c).toNat : ℤ) + T) % c = X := by
      rw [Int.toNat_of_nonneg ha0]
      have : Int.ModEq c ((X - T) % c + T) X := by
        simpa using (Int.mod_modEq (X - T) c).add_right T
      rw [this, Int.emod_eq_of_lt hX0 hXc]
    have e2 : ((((Z + T) % c).toNat : ℤ) - T) % c = Z := by
      rw [Int.toNat_of_nonneg hd0]
      have : Int.ModEq c ((Z + T) % c - T) Z := by
        simpa using (Int.mod_modEq (Z + T) c).sub_right T
      rw [this, Int.emod_eq_of_lt hZ0 hZc]
    simp only [shiftPair]
    rw [e1, e2, ← hX, ← hZ]

lemma doubleCosetReps_sigma {r s c : ℕ} (hr : 0 < r) (hs : 0 < s) (hc : 0 < c) {c' y w T : ℤ}
    (hcc : (c : ℤ) = r * s * c') (hT : T = y * s * c') (hsy : (s : ℤ) * y + 1 = r * w) :
    doubleCosetReps (r * s) (sigmaCusp r s) (sigmaCusp r s) c =
      ((infReps c).image (shiftPair c T) : Set (ℝ × ℝ)) := by
  ext x
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  constructor
  · exact mem_shiftPair hr hs hc hcc hT hsy
  · rintro ⟨p, hp, rfl⟩
    exact shiftPair_mem hr hc hcc hT hsy hp

lemma term_eq (c : ℕ) (hc : 0 < c) (T m n : ℤ) (p : ℕ × ℕ) :
    eAdd (((m : ℝ) * (shiftPair c T p).1 + (n : ℝ) * (shiftPair c T p).2) / c) =
      eAdd ((((m - n) * T : ℤ) : ℝ) / c) * eAdd (((m : ℝ) * p.1 + (n : ℝ) * p.2) / c) := by
  have hc' : (c : ℝ) ≠ 0 := by positivity
  simp only [shiftPair]
  rw [Int.emod_def, Int.emod_def, ← Kl.eAdd_add]
  have : ((m : ℝ) * ((((p.1 : ℤ) + T - c * (((p.1 : ℤ) + T) / c)) : ℤ) : ℝ) +
      (n : ℝ) * ((((p.2 : ℤ) - T - c * (((p.2 : ℤ) - T) / c)) : ℤ) : ℝ)) / c =
      ((((m - n) * T : ℤ) : ℝ) / c + ((m : ℝ) * p.1 + (n : ℝ) * p.2) / c) +
        ((-m * (((p.1 : ℤ) + T) / c) - n * (((p.2 : ℤ) - T) / c) : ℤ) : ℝ) := by
    push_cast; field_simp; ring
  rw [this, Kl.eAdd_add, eAdd_intCast, mul_one]

end HoloAL

open HoloAL in
/-- `S_{1/s,1/s}(m,n;c) = e(θ) S_{∞∞}(m,n;c)` for `rs ∣ c`. -/
theorem kloostermanSum_sigmaCusp_eq {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : Nat.Coprime r s) (hc : 0 < c) (hdvd : r * s ∣ c) (m n : ℤ) :
    ∃ θ : ℝ, kloostermanSum (r * s) (sigmaCusp r s) (sigmaCusp r s) m n c =
      eAdd θ * kloostermanSum (r * s) 1 1 m n c := by
  obtain ⟨y, w, hsy⟩ := bezout hrs
  obtain ⟨c', hc'⟩ := hdvd
  have hcc : (c : ℤ) = r * s * (c' : ℤ) := by rw [hc']; push_cast; ring
  refine ⟨((((m - n) * (y * s * c') : ℤ) : ℝ) / c), ?_⟩
  rw [kloostermanSum_one ⟨c', hc'⟩ m n, Finset.mul_sum]
  unfold kloostermanSum
  rw [doubleCosetReps_sigma hr hs hc hcc rfl hsy, finsum_mem_coe_finset,
    Finset.sum_image (shiftPair_injOn _)]
  exact Finset.sum_congr rfl fun p _ => term_eq c hc _ m n p

theorem norm_kloostermanSum_sigmaCusp {r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hrs : Nat.Coprime r s) (hc : 0 < c) (hdvd : r * s ∣ c) (m n : ℤ) :
    ‖kloostermanSum (r * s) (sigmaCusp r s) (sigmaCusp r s) m n c‖ =
      ‖kloostermanSum (r * s) 1 1 m n c‖ := by
  obtain ⟨θ, hθ⟩ := kloostermanSum_sigmaCusp_eq hr hs hrs hc hdvd m n
  rw [hθ, norm_mul, Kl.norm_eAdd, one_mul]

end Goldbach1745928.V7.Spectral
