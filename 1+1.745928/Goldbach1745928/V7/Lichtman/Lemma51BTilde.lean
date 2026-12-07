import Goldbach1745928.V7.Lichtman.Lemma51KZero

/-!
# Lemma 5.1, step A: `∑_{n''∣y} |b_{y,z}|² ≪ T⁵ (HS)² F / n''` (Lichtman (5.10)–(5.13))

Here `T` is any bound for `τ(m)`, `m ≤ L`.  Cauchy–Schwarz over the divisor choices
`κ = (s₁,s₂,f,k)` of `(y,z) = (fk, s₁s₂)`; the fibre `#{(h₁,h₂) : h₁s₂ − h₂s₁ = k}` is
`≤ (4H/S+1)(s₂,k)`; then the `f`-count `2F(n'',k)/n''` and a `k`-fixing count.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- Integers of `hRange H` in one class mod `m`: at most `4H/m + 1`. -/
theorem card_progression_le {H : ℝ} (hH : 0 ≤ H) {m : ℕ} (hm : 0 < m) (A : Finset ℤ)
    (hA : A ⊆ hRange H) (hmod : ∀ x ∈ A, ∀ y ∈ A, (m : ℤ) ∣ x - y) :
    (A.card : ℝ) ≤ 4 * H / m + 1 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp; positivity
  set K := ⌊H⌋₊
  have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
  have hbd : ∀ x ∈ A, -(K : ℤ) ≤ x ∧ x ≤ K := by
    intro x hx
    have := hA hx
    unfold hRange at this
    exact Finset.mem_Icc.mp (Finset.mem_filter.mp this).1
  set J : ℤ := (2 * K : ℤ) / m
  have hmaps : ∀ x ∈ A, (x - x₀) / m ∈ Finset.Icc (-J) J := by
    intro x hx
    obtain ⟨j, hj⟩ := hmod x hx x₀ hx₀
    rw [hj, Int.mul_ediv_cancel_left _ hmZ.ne']
    have h1 := hbd x hx; have h2 := hbd x₀ hx₀
    have hb1 : (m : ℤ) * j ≤ 2 * K := by linarith
    have hb2 : (m : ℤ) * (-j) ≤ 2 * K := by linarith
    have e1 : j ≤ J := (Int.le_ediv_iff_mul_le hmZ).mpr (by linarith)
    have e2 : -j ≤ J := (Int.le_ediv_iff_mul_le hmZ).mpr (by linarith)
    exact Finset.mem_Icc.mpr ⟨by linarith, e1⟩
  have hinj : Set.InjOn (fun x => (x - x₀) / (m : ℤ)) A := by
    intro x hx y hy hxy
    obtain ⟨j, hj⟩ := hmod x hx x₀ hx₀
    obtain ⟨i, hi⟩ := hmod y hy x₀ hx₀
    simp only at hxy
    rw [hj, hi, Int.mul_ediv_cancel_left _ hmZ.ne', Int.mul_ediv_cancel_left _ hmZ.ne'] at hxy
    have : x - x₀ = y - x₀ := by rw [hj, hi, hxy]
    linarith
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Icc] at hc
  have hJ0 : 0 ≤ J := Int.ediv_nonneg (by positivity) hmZ.le
  have hJ : (J : ℝ) ≤ 2 * H / m := by
    have h1 : J * m ≤ 2 * K := Int.ediv_mul_le _ hmZ.ne'
    have h1' : (J : ℝ) * m ≤ 2 * K := by exact_mod_cast h1
    have hK : (K : ℝ) ≤ H := Nat.floor_le hH
    rw [le_div_iff₀ (by exact_mod_cast hm)]
    linarith
  have : (A.card : ℝ) ≤ 2 * J + 1 := by
    have : ((J + 1 - -J).toNat : ℤ) = 2 * J + 1 := by
      rw [Int.toNat_of_nonneg (by linarith)]; ring
    have h' : (A.card : ℤ) ≤ 2 * J + 1 := by rw [← this]; exact_mod_cast hc
    exact_mod_cast h'
  have e : 4 * H / (m : ℝ) = 2 * (2 * H / m) := by ring
  linarith

/-- `κ(t) = (s₁, s₂, f, k)`. -/
def kap (t : Tup) : ℕ × ℕ × ℤ × ℤ := (t.1, t.2.1, t.2.2.2.2, tK t)

/-- The `(h₁,h₂)`-fibre of `κ`. -/
def kapFib (S H' F : ℝ) (κ : ℕ × ℕ × ℤ × ℤ) : Finset Tup :=
  (tupSet S H' F).filter (fun t => kap t = κ)

/-- `gcd(s₂, |k|)` of `κ`. -/
def kapG (κ : ℕ × ℕ × ℤ × ℤ) : ℕ := Nat.gcd κ.2.1 κ.2.2.2.natAbs

theorem mem_kapFib {S H' F : ℝ} {κ : ℕ × ℕ × ℤ × ℤ} {t : Tup} :
    t ∈ kapFib S H' F κ ↔ t ∈ tupSet S H' F ∧ t.1 = κ.1 ∧ t.2.1 = κ.2.1 ∧
      t.2.2.2.2 = κ.2.2.1 ∧ t.2.2.1 * t.2.1 - t.2.2.2.1 * t.1 = κ.2.2.2 := by
  obtain ⟨s₁, s₂, f, k⟩ := κ
  unfold kapFib kap tK kOf
  simp only [Finset.mem_filter, Prod.mk.injEq]

/-- **Fibre of `κ`:** `#{(h₁,h₂) : h₁s₂ − h₂s₁ = k} ≤ (4H/S+1)(s₂,k)`. -/
theorem card_kapFib_le {S H F : ℝ} (hS : 0 < S) (hH : 0 ≤ H) (κ : ℕ × ℕ × ℤ × ℤ) :
    ((kapFib S H F κ).card : ℝ) ≤ (4 * H / S + 1) * kapG κ := by
  rcases (kapFib S H F κ).eq_empty_or_nonempty with he | ⟨t₀, ht₀⟩
  · rw [he]; simp; positivity
  obtain ⟨s₁, s₂, f, k⟩ := κ
  obtain ⟨ht₀T, e1, e2, -, e4⟩ := mem_kapFib.mp ht₀
  simp only at e1 e2 e4
  have ht₀T' := ht₀T
  unfold tupSet at ht₀T'
  simp only [Finset.mem_product] at ht₀T'
  obtain ⟨hs₁, hs₂, -, -, -⟩ := ht₀T'
  rw [e1] at hs₁; rw [e2] at hs₂
  have hs₁' := (mem_dyadic hS.le).mp hs₁
  have hs₂' := (mem_dyadic hS.le).mp hs₂
  have hs₁0 : 0 < s₁ := by
    have : (0 : ℝ) < s₁ := by linarith [hs₁'.1]
    exact_mod_cast this
  have hs₂0 : 0 < s₂ := by
    have : (0 : ℝ) < s₂ := by linarith [hs₂'.1]
    exact_mod_cast this
  set g := Nat.gcd s₁ s₂
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hs₁0
  set m := s₁ / g
  have hm0 : 0 < m := Nat.div_pos (Nat.gcd_le_left _ hs₁0) hg0
  have hgm : s₁ = m * g := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  set A := (kapFib S H F (s₁, s₂, f, k)).image (fun t => t.2.2.1)
  -- injectivity of `t ↦ h₁`
  have hinj : Set.InjOn (fun t : Tup => t.2.2.1) (kapFib S H F (s₁, s₂, f, k)) := by
    intro t ht t' ht' hh
    obtain ⟨-, a1, a2, a3, a4⟩ := mem_kapFib.mp ht
    obtain ⟨-, b1, b2, b3, b4⟩ := mem_kapFib.mp ht'
    simp only at a1 a2 a3 a4 b1 b2 b3 b4 hh
    rw [a1, a2] at a4; rw [b1, b2] at b4
    have h4 : t.2.2.2.1 * (s₁ : ℤ) = t'.2.2.2.1 * s₁ := by rw [← hh] at b4; linarith
    have h4' : t.2.2.2.1 = t'.2.2.2.1 := mul_right_cancel₀ (by exact_mod_cast hs₁0.ne') h4
    obtain ⟨u1, u2, u3, u4, u5⟩ := t
    obtain ⟨v1, v2, v3, v4, v5⟩ := t'
    simp only at a1 a2 a3 b1 b2 b3 hh h4'
    rw [a1, a2, a3, b1, b2, b3, hh, h4']
  have hcard : (kapFib S H F (s₁, s₂, f, k)).card = A.card :=
    (Finset.card_image_of_injOn hinj).symm
  have hA : A ⊆ hRange H := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    have := (mem_kapFib.mp ht).1
    unfold tupSet at this
    simp only [Finset.mem_product] at this
    exact this.2.2.1
  have hcop : IsCoprime (m : ℤ) ((s₂ / g : ℕ) : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd hg0)
  have hs₂g : s₂ = (s₂ / g) * g := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  have hmod : ∀ x ∈ A, ∀ y ∈ A, (m : ℤ) ∣ x - y := by
    intro x hx y hy
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨-, a1, a2, -, a4⟩ := mem_kapFib.mp ht
    obtain ⟨-, b1, b2, -, b4⟩ := mem_kapFib.mp ht'
    simp only at a1 a2 a4 b1 b2 b4
    rw [a1, a2] at a4; rw [b1, b2] at b4
    have hd : ((m * g : ℕ) : ℤ) ∣ (t.2.2.1 - t'.2.2.1) * (((s₂ / g) * g : ℕ) : ℤ) :=
      ⟨t.2.2.2.1 - t'.2.2.2.1, by rw [← hgm, ← hs₂g]; linarith⟩
    push_cast at hd
    rw [← mul_assoc] at hd
    have hd' := Int.dvd_of_mul_dvd_mul_right (by exact_mod_cast hg0.ne') hd
    exact hcop.dvd_of_dvd_mul_right hd'
  have hb := card_progression_le hH hm0 A hA hmod
  rw [hcard]
  refine hb.trans ?_
  -- `g ≤ (s₂, k)`
  have hgk : g ≤ kapG (s₁, s₂, f, k) := by
    unfold kapG
    simp only
    refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hs₂0) (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) ?_)
    have h1 : (g : ℤ) ∣ s₁ := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
    have h2 : (g : ℤ) ∣ s₂ := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
    have : (g : ℤ) ∣ k := by
      rw [← e4, e1, e2]
      exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
    exact Int.natAbs_dvd_natAbs.mpr this
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have hgk' : (g : ℝ) ≤ kapG (s₁, s₂, f, k) := by exact_mod_cast hgk
  have hmS : S ≤ (m : ℝ) * g := by
    have : (s₁ : ℝ) = m * g := by exact_mod_cast hgm
    linarith [hs₁'.1]
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
  have h4 : 4 * H / m ≤ 4 * H / S * g := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hmpos hS]
    nlinarith
  calc 4 * H / m + 1 ≤ 4 * H / S * g + g := by linarith
    _ = (4 * H / S + 1) * g := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgk' (by positivity)

theorem mem_hRange_bound {H : ℝ} (hH : 0 ≤ H) {h : ℤ} (hh : h ∈ hRange H) :
    h ≠ 0 ∧ |(h : ℝ)| ≤ H := by
  unfold hRange at hh
  obtain ⟨hI, hne⟩ := Finset.mem_filter.mp hh
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hI
  refine ⟨hne, ?_⟩
  have hK : ((⌊H⌋₊ : ℕ) : ℝ) ≤ H := Nat.floor_le hH
  have h1' : -((⌊H⌋₊ : ℕ) : ℝ) ≤ h := by exact_mod_cast h1
  have h2' : (h : ℝ) ≤ ((⌊H⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

/-- Facts on a tuple of `tupSet`. -/
theorem tup_facts {S H F : ℝ} (hS : 0 < S) (hH : 0 ≤ H) (hF : 0 ≤ F) {t : Tup}
    (ht : t ∈ tupSet S H F) :
    0 < t.1 ∧ 0 < t.2.1 ∧ ((t.1 * t.2.1 : ℕ) : ℝ) ≤ 4 * S ^ 2 ∧
      t.2.2.2.2 ≠ 0 ∧ |(t.2.2.2.2 : ℝ)| ≤ F ∧ |(tK t : ℝ)| ≤ 4 * H * S ∧
      |((t.2.2.1 * t.2.1 : ℤ) : ℝ) - tK t| ≤ 2 * H * S ∧ (t.2.2.2.1 ≠ 0) := by
  obtain ⟨s₁, s₂, h₁, h₂, f⟩ := t
  unfold tupSet at ht
  simp only [Finset.mem_product] at ht
  obtain ⟨hs₁, hs₂, hh₁, hh₂, hf⟩ := ht
  have hs₁' := (mem_dyadic hS.le).mp hs₁
  have hs₂' := (mem_dyadic hS.le).mp hs₂
  have a1 := mem_hRange_bound hH hh₁
  have a2 := mem_hRange_bound hH hh₂
  have a3 := mem_hRange_bound hF hf
  have p1 : (0 : ℝ) < s₁ := by linarith [hs₁'.1]
  have p2 : (0 : ℝ) < s₂ := by linarith [hs₂'.1]
  refine ⟨by exact_mod_cast p1, by exact_mod_cast p2, ?_, a3.1, a3.2, ?_, ?_, a2.1⟩
  · push_cast; nlinarith [hs₁'.2, hs₂'.2]
  · unfold tK kOf; simp only; push_cast
    have e1 : |(h₁ : ℝ) * s₂| ≤ H * (2 * S) := by
      rw [abs_mul, abs_of_pos p2]; exact mul_le_mul a1.2 hs₂'.2 p2.le hH
    have e2 : |(h₂ : ℝ) * s₁| ≤ H * (2 * S) := by
      rw [abs_mul, abs_of_pos p1]; exact mul_le_mul a2.2 hs₁'.2 p1.le hH
    calc |(h₁ : ℝ) * s₂ - h₂ * s₁| ≤ |(h₁ : ℝ) * s₂| + |(h₂ : ℝ) * s₁| := abs_sub _ _
      _ ≤ _ := by linarith
  · unfold tK kOf; simp only; push_cast
    have : (h₁ : ℝ) * s₂ - (h₁ * s₂ - h₂ * s₁) = h₂ * s₁ := by ring
    rw [this, abs_mul, abs_of_pos p1]
    nlinarith [mul_le_mul a2.2 hs₁'.2 p1.le hH]

/-- The fibre of `p` in `bYZ`. -/
def yzFib (S H' F : ℝ) (p : ℤ × ℕ) : Finset Tup :=
  (tupSet S H' F).filter (fun t => tK t ≠ 0 ∧ tYZ t = p)

theorem norm_tCoef_le (l : ℕ → ℂ) (hl : ∀ s, ‖l s‖ ≤ 1) (η : ℤ → ℂ) (hη : ∀ h, ‖η h‖ ≤ 1) (a : ℤ) (t : Tup) :
    ‖tCoef l η a t‖ ≤ 1 := by
  unfold tCoef
  split_ifs
  · simp only [norm_mul, Complex.norm_conj]
    have := hl t.1; have := hl t.2.1; have := hη t.2.2.1; have := hη t.2.2.2.1
    have h0 := norm_nonneg (l t.1); have := norm_nonneg (l t.2.1)
    have := norm_nonneg (η t.2.2.1); have := norm_nonneg (η t.2.2.2.1)
    calc _ ≤ (1 : ℝ) * 1 * (1 * 1) := by gcongr
      _ = 1 := by norm_num
  · simp

theorem norm_bYZ_le (l : ℕ → ℂ) (hl : ∀ s, ‖l s‖ ≤ 1) (η : ℤ → ℂ) (hη : ∀ h, ‖η h‖ ≤ 1) (a : ℤ) (S H' F : ℝ) (p : ℤ × ℕ) :
    ‖bYZ l η a S H' F p‖ ≤ (yzFib S H' F p).card := by
  unfold bYZ
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_le_sum (fun t _ => by simpa using norm_tCoef_le l hl η hη a t)

/-- At most `2T²` divisor choices `κ` for a given `p = (y, z)`. -/
theorem card_kap_image_le {S H F L T : ℝ} (hS : 0 < S) (hH : 0 ≤ H) (hF : 0 ≤ F)
    (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hLz : 4 * S ^ 2 ≤ L) (hLy : F * (4 * H * S) ≤ L) (p : ℤ × ℕ)
    (hne : (yzFib S H F p).Nonempty) :
    (((yzFib S H F p).image kap).card : ℝ) ≤ 2 * T ^ 2 := by
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨ht₀T, hk₀, hp₀⟩ := Finset.mem_filter.mp ht₀
  obtain ⟨q1, q2, q3, q4, q5, q6, -, -⟩ := tup_facts hS hH hF ht₀T
  have hz : p.2 = t₀.1 * t₀.2.1 := by rw [← hp₀]; rfl
  have hy : p.1 = t₀.2.2.2.2 * tK t₀ := by rw [← hp₀]; rfl
  have hz0 : 0 < p.2 := by rw [hz]; positivity
  have hy0 : p.1 ≠ 0 := by rw [hy]; exact mul_ne_zero q4 hk₀
  have hzL : (p.2 : ℝ) ≤ L := by rw [hz]; linarith
  have hyL : ((p.1.natAbs : ℕ) : ℝ) ≤ L := by
    rw [Nat.cast_natAbs, Int.cast_abs, hy, Int.cast_mul, abs_mul]
    refine le_trans ?_ hLy
    exact mul_le_mul q5 q6 (abs_nonneg _) hF
  set D : Finset ℤ := (p.1.natAbs.divisors).image (fun d : ℕ => (d : ℤ))
  have hsub : ((yzFib S H F p).image kap).image (fun κ => (κ.1, κ.2.2.1)) ⊆
      p.2.divisors ×ˢ (D ∪ D.image (fun d => -d)) := by
    intro w hw
    obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hκ
    obtain ⟨-, -, hpt⟩ := Finset.mem_filter.mp ht
    have hz' : p.2 = t.1 * t.2.1 := by rw [← hpt]; rfl
    have hy' : p.1 = t.2.2.2.2 * tK t := by rw [← hpt]; rfl
    unfold kap
    simp only [Finset.mem_product, Finset.mem_union]
    refine ⟨Nat.mem_divisors.mpr ⟨⟨t.2.1, hz'⟩, hz0.ne'⟩, ?_⟩
    have hdv : t.2.2.2.2.natAbs ∈ p.1.natAbs.divisors :=
      Nat.mem_divisors.mpr ⟨⟨(tK t).natAbs, by rw [hy', Int.natAbs_mul]⟩, by omega⟩
    rcases Int.natAbs_eq t.2.2.2.2 with h | h
    · exact Or.inl (Finset.mem_image.mpr ⟨_, hdv, h.symm⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨_, Finset.mem_image_of_mem _ hdv, h.symm⟩)
  have hinj : Set.InjOn (fun κ : ℕ × ℕ × ℤ × ℤ => (κ.1, κ.2.2.1))
      ((yzFib S H F p).image kap) := by
    intro κ hκ κ' hκ' he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hκ
    obtain ⟨t', ht', rfl⟩ := Finset.mem_image.mp hκ'
    obtain ⟨htT, -, hpt⟩ := Finset.mem_filter.mp ht
    obtain ⟨htT', -, hpt'⟩ := Finset.mem_filter.mp ht'
    obtain ⟨r1, -, -, r4, -⟩ := tup_facts hS hH hF htT
    unfold kap at he ⊢
    simp only [Prod.mk.injEq] at he ⊢
    have hz1 : t.1 * t.2.1 = t'.1 * t'.2.1 := by
      have a := congrArg Prod.snd hpt; have b := congrArg Prod.snd hpt'
      unfold tYZ at a b; simp only at a b; rw [a, b]
    have hy1 : t.2.2.2.2 * tK t = t'.2.2.2.2 * tK t' := by
      have a := congrArg Prod.fst hpt; have b := congrArg Prod.fst hpt'
      unfold tYZ at a b; simp only at a b; rw [a, b]
    rw [← he.1] at hz1; rw [← he.2] at hy1
    exact ⟨he.1, Nat.eq_of_mul_eq_mul_left r1 hz1, he.2, mul_left_cancel₀ r4 hy1⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_product] at hc
  have hD : (D ∪ D.image (fun d => -d)).card ≤ 2 * p.1.natAbs.divisors.card := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 : D.card ≤ p.1.natAbs.divisors.card := Finset.card_image_le
    have h2 : (D.image (fun d => -d)).card ≤ D.card := Finset.card_image_le
    omega
  have hTz := hT p.2 hz0 hzL
  have hTy := hT p.1.natAbs (Int.natAbs_pos.mpr hy0) hyL
  have hT0 : 0 ≤ T := le_trans (by positivity) hTz
  calc (((yzFib S H F p).image kap).card : ℝ)
      ≤ (p.2.divisors.card : ℝ) * (2 * p.1.natAbs.divisors.card) := by
        have := hc.trans (Nat.mul_le_mul_left _ hD)
        exact_mod_cast this
    _ ≤ T * (2 * T) := mul_le_mul hTz (by linarith) (by positivity) hT0
    _ = 2 * T ^ 2 := by ring

theorem cs_fiber {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β) (G : β → ℝ)
    (c B : ℝ) (_hc : 0 ≤ c) (hB : ((s.image g).card : ℝ) ≤ B)
    (hA : ∀ b ∈ s.image g, ((s.filter (fun x => g x = b)).card : ℝ) ≤ c * G b) :
    (s.card : ℝ) ^ 2 ≤ B * c * ∑ x ∈ s, G (g x) := by
  have hcard : (s.card : ℝ) = ∑ b ∈ s.image g, ((s.filter (fun x => g x = b)).card : ℝ) := by
    rw [Finset.card_eq_sum_card_image g s, Nat.cast_sum]
  have hsum : ∑ x ∈ s, G (g x) =
      ∑ b ∈ s.image g, ((s.filter (fun x => g x = b)).card : ℝ) * G b := by
    rw [Finset.sum_comp (f := G) (g := g)]
    exact Finset.sum_congr rfl (fun b _ => by rw [nsmul_eq_mul])
  rw [hcard, hsum, mul_assoc, Finset.mul_sum]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  refine mul_le_mul hB (Finset.sum_le_sum (fun b hb => ?_)) (by positivity)
    (le_trans (by positivity) hB)
  have h0 : (0 : ℝ) ≤ ((s.filter (fun x => g x = b)).card : ℝ) := by positivity
  have := hA b hb
  nlinarith

/-- **Pointwise Cauchy–Schwarz over divisor choices.** -/
theorem normSq_bYZ_le (l : ℕ → ℂ) (hl : ∀ s, ‖l s‖ ≤ 1) (η : ℤ → ℂ) (hη : ∀ h, ‖η h‖ ≤ 1) (a : ℤ) {S H F L T : ℝ} (hS : 0 < S)
    (hH : 0 ≤ H) (hF : 0 ≤ F)
    (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hLz : 4 * S ^ 2 ≤ L) (hLy : F * (4 * H * S) ≤ L) (p : ℤ × ℕ) :
    ‖bYZ l η a S H F p‖ ^ 2 ≤
      2 * T ^ 2 * (4 * H / S + 1) * ∑ t ∈ yzFib S H F p, (kapG (kap t) : ℝ) := by
  have hb := norm_bYZ_le l hl η hη a S H F p
  rcases (yzFib S H F p).eq_empty_or_nonempty with he | hne
  · rw [he] at hb ⊢
    have : ‖bYZ l η a S H F p‖ = 0 := le_antisymm (by simpa using hb) (norm_nonneg _)
    rw [this]; simp
  have hK := card_kap_image_le hS hH hF hT hLz hLy p hne
  refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
  refine cs_fiber _ kap (fun κ => (kapG κ : ℝ)) _ _ (by positivity) hK (fun κ _ => ?_)
  refine le_trans ?_ (card_kapFib_le (F := F) hS hH κ)
  have : (yzFib S H F p).filter (fun t => kap t = κ) ⊆ kapFib S H F κ := by
    intro t ht
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht1).1, ht2⟩
  exact_mod_cast Finset.card_le_card this

/-- **Sum over `p` with `n ∣ y`.** -/
theorem sum_normSq_bYZ_le (l : ℕ → ℂ) (hl : ∀ s, ‖l s‖ ≤ 1) (η : ℤ → ℂ) (hη : ∀ h, ‖η h‖ ≤ 1) (a : ℤ) {S H F L T : ℝ}
    (hS : 0 < S) (hH : 0 ≤ H) (hF : 0 ≤ F)
    (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hLz : 4 * S ^ 2 ≤ L) (hLy : F * (4 * H * S) ≤ L) (n : ℕ) (P : Finset (ℤ × ℕ))
    (hP : ∀ p ∈ P, (n : ℤ) ∣ p.1) :
    ∑ p ∈ P, ‖bYZ l η a S H F p‖ ^ 2 ≤
      2 * T ^ 2 * (4 * H / S + 1) *
        ∑ t ∈ (tupSet S H F).filter (fun t => tK t ≠ 0 ∧ (n : ℤ) ∣ t.2.2.2.2 * tK t),
          (kapG (kap t) : ℝ) := by
  refine (Finset.sum_le_sum (fun p _ => normSq_bYZ_le l hl η hη a hS hH hF hT hLz hLy p)).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set s := (tupSet S H F).filter (fun t => tK t ≠ 0 ∧ tYZ t ∈ P)
  have h1 : ∑ p ∈ P, ∑ t ∈ yzFib S H F p, (kapG (kap t) : ℝ) = ∑ t ∈ s, (kapG (kap t) : ℝ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := tYZ) (t := P)
      (fun t ht => (Finset.mem_filter.mp ht).2.2)]
    refine Finset.sum_congr rfl (fun p hp => Finset.sum_congr ?_ (fun _ _ => rfl))
    ext t
    simp only [yzFib, s, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, h3 ▸ hp⟩, h3⟩
    · rintro ⟨⟨h1, h2, -⟩, h3⟩; exact ⟨h1, h2, h3⟩
  rw [h1]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro t ht
  obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.mp ht
  exact Finset.mem_filter.mpr ⟨h1, h2, hP _ h3⟩

end

end Goldbach1745928.V7.Lichtman
