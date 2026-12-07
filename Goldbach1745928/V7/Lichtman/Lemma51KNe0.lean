import Goldbach1745928.V7.Lichtman.Lemma51BTilde2
import Goldbach1745928.V7.Lichtman.Lemma51Quint

/-!
# Lemma 5.1, step C: the `k ≠ 0` part of `W₄` as four `quintSum`s, and `‖b̃(n'')‖²`
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real Goldbach1745928.V7.Spectral

noncomputable section

open scoped Classical

theorem sum_hRange_eq (Y : ℝ) (g : ℤ → ℂ) :
    ∑ y ∈ hRange Y, g y = ∑ n ∈ Icc 1 ⌊Y⌋₊, (g (1 * (n : ℤ)) + g (-1 * (n : ℤ))) := by
  have hsplit : hRange Y = (Icc 1 ⌊Y⌋₊).image (fun n : ℕ => (n : ℤ)) ∪
      (Icc 1 ⌊Y⌋₊).image (fun n : ℕ => -(n : ℤ)) := by
    ext y
    simp only [hRange, Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      rcases lt_or_gt_of_ne h3 with h | h
      · exact Or.inr ⟨y.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inl ⟨y.natAbs, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;> refine ⟨⟨by omega, by omega⟩, by omega⟩
  have hdisj : Disjoint ((Icc 1 ⌊Y⌋₊).image (fun n : ℕ => (n : ℤ)))
      ((Icc 1 ⌊Y⌋₊).image (fun n : ℕ => -(n : ℤ))) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨m, hm, hm'⟩ := Finset.mem_image.mp h2
    have := (Finset.mem_Icc.mp hn).1; have := (Finset.mem_Icc.mp hm).1
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun x _ y _ h => by exact_mod_cast h),
    Finset.sum_image (fun x _ y _ h => by simpa using h), ← Finset.sum_add_distrib]
  simp

theorem bYZ_eq_zero_of_not_mem (l : ℕ → ℂ) (η : ℤ → ℂ) (a : ℤ) (S H F : ℝ) (p : ℤ × ℕ)
    (hp : p ∉ ((tupSet S H F).filter (fun t => tK t ≠ 0)).image tYZ) : bYZ l η a S H F p = 0 := by
  unfold bYZ
  refine Finset.sum_eq_zero (fun t ht => absurd ?_ hp)
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨h1, h2⟩, h3⟩

theorem image_subset_box {S H F Y : ℝ} (hS : 1 ≤ S) (hH : 0 ≤ H) (hF : 0 ≤ F)
    (hY : F * (4 * H * S) ≤ Y) :
    ((tupSet S H F).filter (fun t => tK t ≠ 0)).image tYZ ⊆
      hRange Y ×ˢ Ioc ⌊S ^ 2⌋₊ ⌊2 * (2 * S ^ 2)⌋₊ := by
  intro p hp
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨htT, hk⟩ := Finset.mem_filter.mp ht
  obtain ⟨-, -, -, q4, q5, q6, -, -⟩ := tup_facts (by linarith) hH hF htT
  have ht' := htT
  unfold tupSet at ht'
  simp only [Finset.mem_product] at ht'
  have hs₁ := (mem_dyadic (by linarith)).mp ht'.1
  have hs₂ := (mem_dyadic (by linarith)).mp ht'.2.1
  unfold tYZ
  refine Finset.mem_product.mpr ⟨?_, ?_⟩
  · simp only
    refine mem_hRange_of (mul_ne_zero q4 hk) ?_
    rw [Int.cast_mul, abs_mul]
    exact le_trans (mul_le_mul q5 q6 (abs_nonneg _) hF) hY
  · simp only
    refine Finset.mem_Ioc.mpr ⟨?_, ?_⟩
    · rw [Nat.floor_lt (by positivity)]
      push_cast
      nlinarith [hs₁.1, hs₂.1]
    · apply Nat.le_floor
      push_cast
      nlinarith [hs₁.2, hs₂.2]

/-- `Q σ R_z = ∑_{r∼R_z} ∑_{1≤n≤Y} b(σn,r) V(σn,r)`. -/
def Qpart (B V : ℤ × ℕ → ℂ) (σ : ℤ) (Y Rz : ℝ) : ℂ :=
  ∑ r ∈ dyadic Rz, ∑ n ∈ Icc 1 ⌊Y⌋₊, B (σ * n, r) * V (σ * n, r)

/-- **The `k ≠ 0` sum as four pieces.** -/
theorem kne0_split (l : ℕ → ℂ) (η : ℤ → ℂ) (a : ℤ) {S H F Y : ℝ} (hS : 1 ≤ S) (hH : 0 ≤ H) (hF : 0 ≤ F)
    (hY : F * (4 * H * S) ≤ Y) (V : ℤ × ℕ → ℂ) :
    ∑ p ∈ ((tupSet S H F).filter (fun t => tK t ≠ 0)).image tYZ, bYZ l η a S H F p * V p =
      Qpart (bYZ l η a S H F) V 1 Y (S ^ 2) + Qpart (bYZ l η a S H F) V 1 Y (2 * S ^ 2) +
      (Qpart (bYZ l η a S H F) V (-1) Y (S ^ 2) + Qpart (bYZ l η a S H F) V (-1) Y (2 * S ^ 2)) := by
  rw [Finset.sum_subset (image_subset_box hS hH hF hY) (fun p _ hp => by
    rw [bYZ_eq_zero_of_not_mem l η a S H F p hp, zero_mul])]
  rw [Finset.sum_product, sum_hRange_eq, Finset.sum_add_distrib]
  have h1 : ⌊S ^ 2⌋₊ ≤ ⌊2 * S ^ 2⌋₊ := Nat.floor_le_floor (by nlinarith)
  have h2 : ⌊2 * S ^ 2⌋₊ ≤ ⌊2 * (2 * S ^ 2)⌋₊ := Nat.floor_le_floor (by nlinarith)
  unfold Qpart dyadic
  simp only [← Finset.sum_Ioc_consecutive _ h1 h2, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Icc 1 ⌊Y⌋₊) (t := Ioc ⌊S ^ 2⌋₊ ⌊2 * S ^ 2⌋₊),
    Finset.sum_comm (s := Icc 1 ⌊Y⌋₊) (t := Ioc ⌊2 * S ^ 2⌋₊ ⌊2 * (2 * S ^ 2)⌋₊),
    Finset.sum_comm (s := Icc 1 ⌊Y⌋₊) (t := Ioc ⌊S ^ 2⌋₊ ⌊2 * S ^ 2⌋₊),
    Finset.sum_comm (s := Icc 1 ⌊Y⌋₊) (t := Ioc ⌊2 * S ^ 2⌋₊ ⌊2 * (2 * S ^ 2)⌋₊)]

/-- `‖b̃(n'')‖²` of the Theorem 1.8 coefficients is a sum of `|b_p|²` over `p` with `n'' ∣ y`. -/
theorem bTilde_bQ_le (B : ℤ × ℕ → ℂ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (Y Rz : ℝ) {n : ℕ}
    (hn : 0 < n) :
    bTildeNormSq (bQ B σ Y Rz) Y Rz (1 / 2) n ≤
      ∑ p ∈ (Icc 1 ⌊Y⌋₊ ×ˢ Icc 1 ⌊2 * Rz⌋₊).image (fun m : ℕ × ℕ => (σ * (m.1 * n : ℕ), m.2)),
        ‖B p‖ ^ 2 := by
  unfold bTildeNormSq
  have h1 : ⌊2 * (1 / 2 : ℝ)⌋₊ = 1 := by norm_num
  rw [h1]
  simp only [Finset.Icc_self, Finset.sum_singleton]
  rw [Finset.sum_image]
  · rw [Finset.sum_product]
    refine Finset.sum_le_sum (fun m _ => Finset.sum_le_sum (fun r _ => ?_))
    unfold bQ
    split_ifs
    · rfl
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  · intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    have h := mul_left_cancel₀ hσ0 hxy.1
    have h' : x.1 * n = y.1 * n := by exact_mod_cast h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_right hn h') hxy.2

/-- **`‖b̃(n'')‖² ≤ 1280 T⁵ (HS)² F / n''`** for the coefficients of `Qpart`. -/
theorem bTilde_le (l : ℕ → ℂ) (hl : ∀ s, ‖l s‖ ≤ 1) (η : ℤ → ℂ) (hη : ∀ h, ‖η h‖ ≤ 1) (a : ℤ) {S H F L T : ℝ}
    (hS : 0 < S) (hH : 0 ≤ H) (hHS : H ≤ S) (hF : 0 ≤ F) (hT0 : 0 ≤ T)
    (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hLz : 4 * S ^ 2 ≤ L) (hLy : F * (4 * H * S) ≤ L) (hL : 4 * H * S ≤ L)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (Y Rz : ℝ) {n : ℕ} (hn : 0 < n) (hnL : (n : ℝ) ≤ L) :
    bTildeNormSq (bQ (bYZ l η a S H F) σ Y Rz) Y Rz (1 / 2) n ≤
      1280 * T ^ 5 * H ^ 2 * S ^ 2 * F / n := by
  refine (bTilde_bQ_le _ hσ Y Rz hn).trans ?_
  refine (sum_normSq_bYZ_final l hl η hη a hS hH hF hT0 hT hLz hLy hL hn hnL _ ?_).trans ?_
  · intro p hp
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hp
    exact Dvd.dvd.mul_left (by push_cast; exact dvd_mul_left _ _) _
  · have h5 : 4 * H / S + 1 ≤ 5 := by
      rw [div_add_one hS.ne', div_le_iff₀ hS]; linarith
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [div_le_div_iff_of_pos_right hn']
    have : 0 ≤ T ^ 5 * H ^ 2 * S ^ 2 * F := by positivity
    nlinarith

/-- Majorant of `𝒥²/B_t` (Lichtman (1.9) with `'S' = 1/2`, `q₀ = 1`). -/
def J2bd (θ A C D Y Z nsd : ℝ) : ℝ :=
  nsd * A ^ θ * (C * (Y + Z) * (C + D * Z) + A * Y * Z) +
    (C * (C * D * Real.sqrt Z) ^ (2 * θ) * (Y + Z) ^ (1 - θ) * (C + D * Z) ^ (1 - 2 * θ) +
      D ^ 2 * Y * Z)

theorem lichtmanJsq_le {θ : ℝ} (_hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1 / 2) (a : ℤ) {C D Y Z Bt : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hBt : 0 ≤ Bt)
    (b : ℕ → ℕ → ℕ → ℂ)
    (hb : ∀ n ∈ smoothDivisors a (2 * Y), bTildeNormSq b Y Z (1 / 2) n ≤ Bt / n)
    (hb1 : bTildeNormSq b Y Z (1 / 2) 1 ≤ Bt) :
    lichtmanJsq θ a 1 C D Y Z (1 / 2) b ≤
      Bt * J2bd θ |(a : ℝ)| C D Y Z (smoothDivisors a (2 * Y)).card := by
  unfold lichtmanJsq J2bd
  set A := |(a : ℝ)|
  have hA : 0 ≤ A := abs_nonneg _
  have hbt0 : ∀ n, 0 ≤ bTildeNormSq b Y Z (1 / 2) n := fun n => by
    unfold bTildeNormSq; positivity
  have hterm : ∀ n ∈ smoothDivisors a (2 * Y),
      (A * n) ^ θ * (C * (1 / 2) * (Y / n + Z * (1 / 2)) * (C + D * Z) + A * Y * Z * (1 / 2)) *
        bTildeNormSq b Y Z (1 / 2) n ≤
      Bt * (A ^ θ * (C * (Y + Z) * (C + D * Z) + A * Y * Z)) := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by
      unfold smoothDivisors at hn
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hn0 : (0 : ℝ) < n := by linarith
    have hpow : (n : ℝ) ^ θ ≤ n := by
      calc (n : ℝ) ^ θ ≤ (n : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = n := Real.rpow_one _
    have hX : 0 ≤ C * (1 / 2) * (Y / n + Z * (1 / 2)) * (C + D * Z) + A * Y * Z * (1 / 2) := by
      positivity
    have hX' : C * (1 / 2) * (Y / n + Z * (1 / 2)) * (C + D * Z) + A * Y * Z * (1 / 2) ≤
        C * (Y + Z) * (C + D * Z) + A * Y * Z := by
      have : Y / n ≤ Y := div_le_self hY hn1
      have h1 : C * (1 / 2) * (Y / n + Z * (1 / 2)) ≤ C * (Y + Z) := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ C + D * Z)
      nlinarith [mul_nonneg (mul_nonneg hA hY) hZ]
    rw [Real.mul_rpow hA hn0.le]
    have hb' := hb n hn
    calc A ^ θ * (n : ℝ) ^ θ *
          (C * (1 / 2) * (Y / n + Z * (1 / 2)) * (C + D * Z) + A * Y * Z * (1 / 2)) *
          bTildeNormSq b Y Z (1 / 2) n
        ≤ A ^ θ * n * (C * (Y + Z) * (C + D * Z) + A * Y * Z) * (Bt / n) := by
          gcongr
          · exact hbt0 n
    _ = _ := by field_simp
  have h1 := Finset.sum_le_sum hterm
  rw [Finset.sum_const, nsmul_eq_mul] at h1
  have h2 : (C * (1 / 2) * (C * D * Real.sqrt Z) ^ (2 * θ) * (Y + Z * (1 / 2)) ^ (1 - θ) *
        (C + D * Z) ^ (1 - 2 * θ) + D ^ 2 * Y * Z) * bTildeNormSq b Y Z (1 / 2) 1 ≤
      Bt * (C * (C * D * Real.sqrt Z) ^ (2 * θ) * (Y + Z) ^ (1 - θ) * (C + D * Z) ^ (1 - 2 * θ) +
        D ^ 2 * Y * Z) := by
    have hYZ : (Y + Z * (1 / 2)) ^ (1 - θ) ≤ (Y + Z) ^ (1 - θ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have e : 0 ≤ C * (C * D * Real.sqrt Z) ^ (2 * θ) := by positivity
    have e2 : 0 ≤ (C + D * Z) ^ (1 - 2 * θ) := by positivity
    have e3 : 0 ≤ (Y + Z * (1 / 2)) ^ (1 - θ) := by positivity
    have h3 : C * (1 / 2) * (C * D * Real.sqrt Z) ^ (2 * θ) * (Y + Z * (1 / 2)) ^ (1 - θ) *
        (C + D * Z) ^ (1 - 2 * θ) ≤
        C * (C * D * Real.sqrt Z) ^ (2 * θ) * (Y + Z) ^ (1 - θ) * (C + D * Z) ^ (1 - 2 * θ) := by
      have := mul_le_mul_of_nonneg_left hYZ e
      have := mul_le_mul_of_nonneg_right this e2
      nlinarith [mul_nonneg (mul_nonneg e e3) e2]
    have hX : 0 ≤ C * (1 / 2) * (C * D * Real.sqrt Z) ^ (2 * θ) * (Y + Z * (1 / 2)) ^ (1 - θ) *
        (C + D * Z) ^ (1 - 2 * θ) + D ^ 2 * Y * Z := by positivity
    calc _ ≤ (C * (1 / 2) * (C * D * Real.sqrt Z) ^ (2 * θ) * (Y + Z * (1 / 2)) ^ (1 - θ) *
          (C + D * Z) ^ (1 - 2 * θ) + D ^ 2 * Y * Z) * Bt :=
          mul_le_mul_of_nonneg_left hb1 hX
      _ ≤ _ := by rw [mul_comm]; gcongr
  simp only [Nat.cast_one, one_mul]
  nlinarith

theorem smoothDivisors_neg (a : ℤ) (M : ℝ) : smoothDivisors (-a) M = smoothDivisors a M := by
  unfold smoothDivisors; rw [Int.natAbs_neg]

theorem bQ_coprime (l : ℕ → ℂ) (η : ℤ → ℂ) (a : ℤ) (S H F : ℝ) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (Y Rz : ℝ) : QuintCoprime (σ * a) (bQ (bYZ l η a S H F) σ Y Rz) := by
  intro n r s h
  unfold bQ at h
  split_ifs at h with hc
  · obtain ⟨rfl, -, -, -⟩ := hc
    unfold bYZ at h
    obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.mem_filter] at ht
    have hr : t.1 * t.2.1 = r := congrArg Prod.snd ht.2.2
    unfold tCoef at hne
    split_ifs at hne with hcop
    · subst hr
      have h1 : (σ * a).natAbs = a.natAbs := by
        rcases hσ with rfl | rfl <;> simp
      rw [Int.gcd, h1, Nat.cast_one, mul_one, Int.natAbs_natCast]
      exact hcop.symm
    · exact absurd rfl hne
  · exact absurd rfl h

/-- **Theorem 1.8 applied to one piece `Qpart`.** -/
theorem Qpart_le {K0 ε ε0 : ℝ} (hε01 : 0 < ε0) (hε1 : ε0 ≤ 1) {Cst : ℝ} (hCst : 0 ≤ Cst)
    (h18 : ∀ C D N R S : ℝ, 1 ≤ C → 1 ≤ D → 1 ≤ N → 1 ≤ R → 1 / 2 ≤ S →
      ∀ b : ℕ → ℕ → ℕ → ℂ, QuintSupport N R S b →
      ∀ g : (Fin 5 → ℝ) → ℂ, Thm18Weight C D ε0 lB g → IsProdWeight g →
      ∀ a : ℤ, a ≠ 0 → QuintCoprime a b →
        ‖quintSum a 1 0 0 C D N R S b g‖ ≤
          Cst * (|(a : ℝ)| * (1 : ℕ) * C * D * N * R * S) ^ (ε + K0 * ε0) *
            ((1 : ℕ) : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt (lichtmanJsq (7 / 32) a 1 C D N R S b))
    (l : ℕ → ℂ) (hl : ∀ s, ‖l s‖ ≤ 1) (η : ℤ → ℂ) (hη : ∀ h, ‖η h‖ ≤ 1) {a : ℤ} (ha : a ≠ 0) {S H F L T : ℝ}
    (hS : 0 < S) (hH : 0 ≤ H) (hHS : H ≤ S) (hF : 0 ≤ F) (hT0 : 0 ≤ T)
    (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hLz : 4 * S ^ 2 ≤ L) (hLy : F * (4 * H * S) ≤ L) (hL : 4 * H * S ≤ L)
    {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {Y Rz Tb Tc : ℝ} (hY : 1 ≤ Y) (hYL : 2 * Y ≤ L) (hRz : 1 ≤ Rz)
    (hTb : 2 ≤ Tb) (hTc : 2 ≤ Tc) :
    ‖Qpart (bYZ l η a S H F) (fun p => Vyz a Tb Tc p.1 p.2) σ Y Rz‖ ≤
      Cst * (|(a : ℝ)| * (4 / 5 * Tc) * (4 / 5 * Tb) * Y * Rz * (1 / 2)) ^ (ε + K0 * ε0) *
        Real.sqrt ((1280 * T ^ 5 * H ^ 2 * S ^ 2 * F) *
          J2bd (7 / 32) |(a : ℝ)| (4 / 5 * Tc) (4 / 5 * Tb) Y Rz
            (smoothDivisors a (2 * Y)).card) := by
  have hσa : σ * a ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) ha
  have habs : |((σ * a : ℤ) : ℝ)| = |(a : ℝ)| := by
    rcases hσ with rfl | rfl <;> simp
  have hsd : smoothDivisors (σ * a) (2 * Y) = smoothDivisors a (2 * Y) := by
    rcases hσ with rfl | rfl
    · simp
    · rw [neg_one_mul, smoothDivisors_neg]
  have heq := quintSum_eq (bYZ l η a S H F) a σ (Tb := Tb) (Tc := Tc) (by linarith : (0:ℝ) < Y)
    (by linarith : (0:ℝ) < Rz)
  have hQ : Qpart (bYZ l η a S H F) (fun p => Vyz a Tb Tc p.1 p.2) σ Y Rz =
      quintSum (σ * a) 1 0 0 (4 / 5 * Tc) (4 / 5 * Tb) Y Rz (1 / 2) (bQ (bYZ l η a S H F) σ Y Rz)
        (lWeight Tc Tb Y (2 * Rz) 1) := by
    rw [heq]; rfl
  rw [hQ]
  have hmain := h18 (4 / 5 * Tc) (4 / 5 * Tb) Y Rz (1 / 2) (by linarith) (by linarith) hY hRz
    (by norm_num) (bQ (bYZ l η a S H F) σ Y Rz) (bQ_support _ σ (by linarith)) _
    (lWeight_spec (Y := Y) (Z := 2 * Rz) (W := 1) hε01 hε1 hTc hTb (by linarith) (by linarith) one_pos) ⟨fun j t => ((wShape Tc Tb Y (2 * Rz) 1 j t : ℝ) : ℂ), fun _ => rfl⟩ (σ * a) hσa (bQ_coprime l η a S H F hσ Y Rz)
  refine hmain.trans ?_
  rw [habs]
  simp only [Nat.cast_one, mul_one, Real.one_rpow]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
  refine (lichtmanJsq_le (θ := 7 / 32) (C := 4 / 5 * Tc) (D := 4 / 5 * Tb) (Y := Y) (Z := Rz)
    (Bt := 1280 * T ^ 5 * H ^ 2 * S ^ 2 * F) (by norm_num) (by norm_num) (σ * a) (by linarith) (by linarith)
    (by linarith) (by linarith) (by positivity) _ ?_ ?_).trans (le_of_eq ?_)
  · intro n hn
    have hn' := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hnL : (n : ℝ) ≤ L := by
      have : (n : ℝ) ≤ 2 * Y := (Nat.le_floor_iff (by linarith)).mp hn'.2
      linarith
    exact bTilde_le l hl η hη a hS hH hHS hF hT0 hT hLz hLy hL hσ Y Rz hn'.1 hnL
  · have := bTilde_le l hl η hη a hS hH hHS hF hT0 hT hLz hLy hL hσ Y Rz one_pos (by
      push_cast; linarith)
    simpa using this
  · rw [habs, hsd]

end

end Goldbach1745928.V7.Lichtman
