import Goldbach1745928.V7.Spectral.Thm102SepTerm

/-!
# Spectral layer, Theorem 10.2: finite-sum bookkeeping of the separation (owner: yuju)

`quintDual = ∑_{ℓ<3} ∑_r ∑_s ∑_m ∑_{n∈(N/2,N]} ∑_{c ≤ 8C, (c,r)=1} χ(x/Z_ℓ) · E(m,n,r,s,c)`
for a normalized product slice `g = u(c)v(t)w(n,r,s)` (plan steps 1–4, notes/yuju.md wave 10).
-/

noncomputable section

open Complex Finset

namespace Goldbach1745928.V7.Spectral

namespace Thm102S

/-- `x = 4π√(|a|mn)/(cs√r)`. -/
def xx (a : ℤ) (m n r s c : ℕ) : ℝ :=
  4 * Real.pi * Real.sqrt (|(a : ℝ)| * m * n) / (c * s * Real.sqrt r)

/-- The `(m,n,r,s,c)` summand of `quintDual` after `dualWeight_slice`. -/
def Ee (b : ℕ → ℕ → ℕ → ℂ) (w : ℝ → ℝ → ℝ → ℂ) (u v : ℝ → ℂ) (sgn a : ℤ)
    (m n r s c : ℕ) : ℂ :=
  b n r s * w n r s * (1 / ((s : ℂ) * c)) *
    kloosterman ((m * invMod r (s * c) : ℕ) : ℤ) (sgn * a * n) (s * c) *
    (u c * Thm102P.ft v ((sgn : ℝ) * (m / ((s : ℝ) * c))))

lemma pos_of_mem_dyadic {X : ℝ} {m : ℕ} (h : m ∈ dyadic X) : 0 < m := by
  simp only [dyadic, Finset.mem_Ioc] at h; omega

lemma dyadic_half_sub {N : ℝ} (_hN : 0 ≤ N) : dyadic (N / 2) ⊆ Finset.Icc 1 ⌊N⌋₊ := by
  intro n hn
  have h0 := pos_of_mem_dyadic hn
  simp only [dyadic, Finset.mem_Ioc] at hn
  rw [show 2 * (N / 2) = N by ring] at hn
  simp only [Finset.mem_Icc]; omega

lemma mem_dyadic_half {N : ℝ} (hN : 0 ≤ N) {n : ℕ} (h1 : N / 2 < n) (h2 : (n : ℝ) ≤ N) :
    n ∈ dyadic (N / 2) := by
  simp only [dyadic, Finset.mem_Ioc]
  rw [show 2 * (N / 2) = N by ring]
  exact ⟨(Nat.floor_lt (by positivity)).mpr h1, Nat.le_floor h2⟩

/-- Steps 1–2: dual weight of the slice, `n ∈ (N/2,N]`, `c ≤ 8C`. -/
lemma quintDual_eq_E1 (sgn a : ℤ) {C M N R S : ℝ} (hC : 0 < C) (hN : 0 ≤ N)
    {b : ℕ → ℕ → ℕ → ℂ} (hb : QuintSupport N R S b) (hbd : DyadicN N b)
    {g : (Fin 5 → ℝ) → ℂ} {u v : ℝ → ℂ} {w : ℝ → ℝ → ℝ → ℂ}
    (hg : ∀ x, g x = u (x 0) * v (x 1) * w (x 2) (x 3) (x 4))
    (hu : tsupport u ⊆ Set.Ioc C (2 * C)) :
    quintDual sgn a C M N R S b g =
      ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
        ∑ m ∈ dyadic M, ∑ n ∈ dyadic (N / 2),
          ∑ c ∈ (Finset.Icc 1 ⌊8 * C⌋₊).filter (fun c => Nat.Coprime c r),
            Ee b w u v sgn a m n r s c := by
  unfold quintDual
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
    Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.sum_subset (dyadic_half_sub hN)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    symm
    rw [← Finset.sum_subset (s₁ := (Finset.Icc 1 ⌊2 * C⌋₊).filter (fun c => Nat.Coprime c r))]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [dualWeight_slice hg, Ee, mul_div_assoc]; ring
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_Icc] at hc ⊢
      refine ⟨⟨hc.1.1, le_trans hc.1.2 (Nat.floor_le_floor (by linarith))⟩, hc.2⟩
    · intro c hc hc'
      simp only [Finset.mem_filter, Finset.mem_Icc, not_and] at hc hc'
      have hlt : ⌊2 * C⌋₊ < c := by
        by_contra h; exact hc' ⟨hc.1.1, by omega⟩ hc.2
      have hgt : 2 * C < c := by
        have := Nat.lt_of_floor_lt hlt; exact this
      have hu0 : u c = 0 := image_eq_zero_of_notMem_tsupport fun h => by
        have := (hu h).2; linarith
      simp [Ee, hu0]
  · intro n _ hn
    by_cases hb0 : b n r s = 0
    · simp [hb0]
    · exact absurd (mem_dyadic_half hN (hbd n r s hb0) (hb n r s hb0).2.1) hn

/-- Step 3: the partition of unity `∑_{ℓ<3} χ(x/Z_ℓ) = 1` on the support of `u(c)`. -/
lemma Ee_eq_sum (sgn a : ℤ) (ha : a ≠ 0) {C M N : ℝ} (hC : 0 < C) (hM : 0 ≤ M) (hN : 0 ≤ N)
    {b : ℕ → ℕ → ℕ → ℂ} {u v : ℝ → ℂ} {w : ℝ → ℝ → ℝ → ℂ}
    (hu : tsupport u ⊆ Set.Ioc C (2 * C)) {m n r s c : ℕ} (hr : 0 < r) (hs : 0 < s)
    (hm : m ∈ dyadic M) (hn : n ∈ dyadic (N / 2)) :
    Ee b w u v sgn a m n r s c =
      ∑ ℓ ∈ range 3, (chiP (xx a m n r s c / (Z0 a C M N r s * 2 ^ ℓ)) : ℂ) *
        Ee b w u v sgn a m n r s c := by
  by_cases hu0 : u c = 0
  · simp [Ee, hu0]
  · have hcs : (c : ℝ) ∈ Set.Ioc C (2 * C) := hu (subset_tsupport _ hu0)
    obtain ⟨h1, h2⟩ := x_range a ha hC hM hN hr hs hcs.1 hcs.2 hm hn
    have hZ : 0 < Z0 a C M N r s := by
      rcases hM.lt_or_eq with hM' | hM'
      · rcases hN.lt_or_eq with hN' | hN'
        · exact Z0_pos a ha hC hM' hN' hr hs
        · subst hN'; simp [dyadic] at hn
      · subst hM'; simp [dyadic] at hm
    have hsum := sum_chiP hZ 3 h1 h2
    rw [← Finset.sum_mul, xx, x_eq, ← Complex.ofReal_sum, hsum]; simp

/-- Steps 1–4. -/
theorem quintDual_eq_E (sgn a : ℤ) (ha : a ≠ 0) {C M N R S : ℝ} (hC : 0 < C) (hM : 0 ≤ M)
    (hN : 0 ≤ N) {b : ℕ → ℕ → ℕ → ℂ} (hb : QuintSupport N R S b) (hbd : DyadicN N b)
    {g : (Fin 5 → ℝ) → ℂ} {u v : ℝ → ℂ} {w : ℝ → ℝ → ℝ → ℂ}
    (hg : ∀ x, g x = u (x 0) * v (x 1) * w (x 2) (x 3) (x 4))
    (hu : tsupport u ⊆ Set.Ioc C (2 * C)) :
    quintDual sgn a C M N R S b g =
      ∑ ℓ ∈ range 3, ∑ r ∈ dyadic R, ∑ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
        ∑ m ∈ dyadic M, ∑ n ∈ dyadic (N / 2),
          ∑ c ∈ (Finset.Icc 1 ⌊8 * C⌋₊).filter (fun c => Nat.Coprime c r),
            (chiP (xx a m n r s c / (Z0 a C M N r s * 2 ^ ℓ)) : ℂ) *
              Ee b w u v sgn a m n r s c := by
  rw [quintDual_eq_E1 sgn a hC hN hb hbd hg hu]
  have hin : ∀ r ∈ dyadic R, ∀ s ∈ (dyadic S).filter (fun s => Nat.Coprime r s),
      ∀ m ∈ dyadic M, ∀ n ∈ dyadic (N / 2),
      ∑ c ∈ (Finset.Icc 1 ⌊8 * C⌋₊).filter (fun c => Nat.Coprime c r),
          Ee b w u v sgn a m n r s c =
        ∑ ℓ ∈ range 3, ∑ c ∈ (Finset.Icc 1 ⌊8 * C⌋₊).filter (fun c => Nat.Coprime c r),
          (chiP (xx a m n r s c / (Z0 a C M N r s * 2 ^ ℓ)) : ℂ) *
            Ee b w u v sgn a m n r s c := by
    intro r hr s hs m hm n hn
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact Ee_eq_sum sgn a ha hC hM hN hu (pos_of_mem_dyadic hr)
      (pos_of_mem_dyadic (Finset.mem_filter.mp hs).1) hm hn
  exact (Finset.sum_congr rfl fun r hr =>
    (Finset.sum_congr rfl fun s hs =>
      (Finset.sum_congr rfl fun m hm =>
        (Finset.sum_congr rfl fun n hn => hin r hr s hs m hm n hn).trans
          Finset.sum_comm).trans Finset.sum_comm).trans Finset.sum_comm).trans
    Finset.sum_comm

end Thm102S

end Goldbach1745928.V7.Spectral
