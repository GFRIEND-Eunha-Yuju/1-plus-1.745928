import Goldbach1745928.V7.Lichtman.Lemma51BTilde

/-!
# Lemma 5.1, step A (cont.): the `f`-count and the `k`-fixing count

`∑_{t : k≠0, n∣fk} (s₂,k) ≤ (2F/n) · 64 T³ H² S²`, hence
`∑_{p : n∣y} |b_p|² ≤ 256 T⁵ (4H/S+1) H²S² F / n`  (Lichtman (5.13)).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- Generic fibre count. -/
theorem sum_le_card_fiber_mul {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β)
    (R : Finset β) (F : β → ℝ) (T : ℝ) (hF : ∀ b, 0 ≤ F b) (hg : ∀ x ∈ s, g x ∈ R)
    (hT : ∀ b ∈ R, ((s.filter (fun x => g x = b)).card : ℝ) ≤ T) :
    ∑ x ∈ s, F (g x) ≤ T * ∑ b ∈ R, F b := by
  rw [← Finset.sum_fiberwise_of_maps_to hg, Finset.mul_sum]
  refine Finset.sum_le_sum (fun b hb => ?_)
  rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2]),
    Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hT b hb) (hF b)

theorem card_hRange_le {H : ℝ} (hH : 0 ≤ H) : ((hRange H).card : ℝ) ≤ 2 * H := by
  have := card_hRange_dvd_le hH (d := 1) one_pos
  simpa using this

/-- `∑_{s ∼ S} (s, m) ≤ 4S τ(m)`. -/
theorem sum_gcd_dyadic_le {S : ℝ} (hS : 0 ≤ S) {m : ℕ} (hm : 0 < m) :
    ∑ s ∈ dyadic S, ((Nat.gcd s m : ℕ) : ℝ) ≤ 4 * S * m.divisors.card := by
  have hsub : (dyadic S).image (fun s : ℕ => (s : ℤ)) ⊆ hRange (2 * S) := by
    intro h hh
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hh
    have hs' := (mem_dyadic hS).mp hs
    unfold hRange
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
    · exact_mod_cast Nat.le_floor hs'.2
    · have : (0 : ℝ) < s := by linarith [hs'.1]
      have : 0 < s := by exact_mod_cast this
      omega
  have e : ∑ s ∈ dyadic S, ((Nat.gcd s m : ℕ) : ℝ) =
      ∑ h ∈ (dyadic S).image (fun s : ℕ => (s : ℤ)), ((Nat.gcd h.natAbs m : ℕ) : ℝ) := by
    rw [Finset.sum_image (fun x _ y _ h => by exact_mod_cast h)]
    simp
  rw [e]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  have := sum_gcd_hRange_le (H := 2 * S) (by positivity) hm
  linarith

theorem mem_hRange_of {H : ℝ} {k : ℤ} (hk : k ≠ 0) (h : |(k : ℝ)| ≤ H) : k ∈ hRange H := by
  unfold hRange
  have h0 : (0 : ℝ) ≤ H := le_trans (abs_nonneg _) h
  have hn : k.natAbs ≤ ⌊H⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_natAbs, Int.cast_abs]; exact h
  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hk⟩

/-- **`k`-fixing count.** For fixed `(s₂, h₁)`: `#{(s₁,h₂) : h₁s₂ − h₂s₁ = k} ≤ τ(|h₂s₁|) ≤ T`. -/
theorem inner_kfix {S H L T : ℝ} (hS : 0 < S) (hH : 0 ≤ H) (hT0 : 0 ≤ T)
    (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T) (hL : 2 * H * S ≤ L)
    {s₂ : ℕ} (hs₂ : s₂ ∈ dyadic S) {h₁ : ℤ} (hh₁ : h₁ ∈ hRange H) (Ψ : ℤ → ℝ)
    (hΨ : ∀ k, 0 ≤ Ψ k) :
    ∑ s₁ ∈ dyadic S, ∑ h₂ ∈ hRange H,
        (if kOf s₁ s₂ h₁ h₂ ≠ 0 then Ψ (kOf s₁ s₂ h₁ h₂) else 0) ≤
      T * ∑ k ∈ hRange (4 * H * S), Ψ k := by
  set s := (dyadic S ×ˢ hRange H).filter (fun x => kOf x.1 s₂ h₁ x.2 ≠ 0)
  have e : ∑ s₁ ∈ dyadic S, ∑ h₂ ∈ hRange H,
      (if kOf s₁ s₂ h₁ h₂ ≠ 0 then Ψ (kOf s₁ s₂ h₁ h₂) else 0) =
      ∑ x ∈ s, Ψ (kOf x.1 s₂ h₁ x.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
  rw [e]
  have hfacts : ∀ x ∈ dyadic S ×ˢ hRange H, 0 < x.1 ∧ x.2 ≠ 0 ∧
      |((x.2 * x.1 : ℤ) : ℝ)| ≤ 2 * H * S ∧ |((kOf x.1 s₂ h₁ x.2 : ℤ) : ℝ)| ≤ 4 * H * S := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    have t := tup_facts (t := (x.1, s₂, h₁, x.2, 1)) (F := 1) hS hH zero_le_one (by
      unfold tupSet
      simp only [Finset.mem_product]
      refine ⟨hx1, hs₂, hh₁, hx2, mem_hRange_of one_ne_zero (by simp)⟩)
    obtain ⟨t1, -, -, -, -, t6, t7, t8⟩ := t
    unfold tK at t6 t7
    simp only at t1 t6 t7 t8
    refine ⟨t1, t8, ?_, t6⟩
    unfold kOf at t7
    have : ((h₁ * s₂ : ℤ) : ℝ) - ((h₁ * s₂ - x.2 * x.1 : ℤ) : ℝ) = ((x.2 * x.1 : ℤ) : ℝ) := by
      push_cast; ring
    rw [this] at t7; exact t7
  refine sum_le_card_fiber_mul s (fun x => kOf x.1 s₂ h₁ x.2) _ Ψ T hΨ ?_ ?_
  · intro x hx
    obtain ⟨hx, hk⟩ := Finset.mem_filter.mp hx
    exact mem_hRange_of hk (hfacts x hx).2.2.2
  · intro k _
    rcases (s.filter (fun x => kOf x.1 s₂ h₁ x.2 = k)).eq_empty_or_nonempty with he | ⟨x₀, hx₀⟩
    · rw [he]; simpa using hT0
    obtain ⟨hx₀s, hx₀k⟩ := Finset.mem_filter.mp hx₀
    obtain ⟨q1, q2, q3, -⟩ := hfacts x₀ (Finset.mem_filter.mp hx₀s).1
    have hm : h₁ * (s₂ : ℤ) - k = x₀.2 * x₀.1 := by rw [← hx₀k]; unfold kOf; ring
    have hm0 : h₁ * (s₂ : ℤ) - k ≠ 0 := by rw [hm]; exact mul_ne_zero q2 (by exact_mod_cast q1.ne')
    have hmL : (((h₁ * (s₂ : ℤ) - k).natAbs : ℕ) : ℝ) ≤ L := by
      rw [Nat.cast_natAbs, Int.cast_abs, hm]; linarith
    refine le_trans ?_ (hT (h₁ * (s₂ : ℤ) - k).natAbs (Int.natAbs_pos.mpr hm0) hmL)
    have hinj : Set.InjOn (fun x : ℕ × ℤ => x.1) (s.filter (fun x => kOf x.1 s₂ h₁ x.2 = k)) := by
      intro x hx y hy hxy
      have a := (Finset.mem_filter.mp hx).2
      have b := (Finset.mem_filter.mp hy).2
      have hx1 := (hfacts x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
      simp only at hxy
      unfold kOf at a b
      rw [hxy] at a
      have : x.2 * (y.1 : ℤ) = y.2 * y.1 := by linarith
      have h2 := mul_right_cancel₀ (by rw [← hxy]; exact_mod_cast hx1.ne') this
      exact Prod.ext hxy h2
    have hmaps : ∀ x ∈ s.filter (fun x => kOf x.1 s₂ h₁ x.2 = k), x.1 ∈ (h₁ * (s₂ : ℤ) - k).natAbs.divisors := by
      intro x hx
      have a := (Finset.mem_filter.mp hx).2
      have : h₁ * (s₂ : ℤ) - k = x.2 * x.1 := by rw [← a]; unfold kOf; ring
      refine Nat.mem_divisors.mpr ⟨⟨x.2.natAbs, ?_⟩, Int.natAbs_ne_zero.mpr hm0⟩
      rw [this, Int.natAbs_mul]; simp [mul_comm]
    exact_mod_cast Finset.card_le_card_of_injOn _ hmaps hinj

/-- **Steps A2–A3.** -/
theorem sum_kapG_le {n : ℕ} (hn : 0 < n) {S H F L T : ℝ} (hS : 0 < S) (hH : 0 ≤ H) (hF : 0 ≤ F)
    (hT0 : 0 ≤ T) (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hL : 4 * H * S ≤ L) (hnL : (n : ℝ) ≤ L) :
    ∑ t ∈ (tupSet S H F).filter (fun t => tK t ≠ 0 ∧ (n : ℤ) ∣ t.2.2.2.2 * tK t),
        (kapG (kap t) : ℝ) ≤ 2 * F / n * (64 * T ^ 3 * H ^ 2 * S ^ 2) := by
  set Ψ : ℕ → ℤ → ℝ := fun s₂ k => (Nat.gcd s₂ k.natAbs : ℝ) * (Nat.gcd n k.natAbs : ℝ)
  have hΨ : ∀ s₂ k, 0 ≤ Ψ s₂ k := fun _ _ => by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  -- step A2: the `f`-sum
  have hA2 : ∑ t ∈ (tupSet S H F).filter (fun t => tK t ≠ 0 ∧ (n : ℤ) ∣ t.2.2.2.2 * tK t),
        (kapG (kap t) : ℝ) ≤
      2 * F / n * ∑ s₁ ∈ dyadic S, ∑ s₂ ∈ dyadic S, ∑ h₁ ∈ hRange H, ∑ h₂ ∈ hRange H,
        (if kOf s₁ s₂ h₁ h₂ ≠ 0 then Ψ s₂ (kOf s₁ s₂ h₁ h₂) else 0) := by
    rw [Finset.sum_filter]
    unfold tupSet
    simp only [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum (fun s₁ _ => Finset.sum_le_sum (fun s₂ _ =>
      Finset.sum_le_sum (fun h₁ _ => Finset.sum_le_sum (fun h₂ _ => ?_))))
    unfold kap kapG tK
    simp only
    split_ifs with hk
    · rw [← Finset.sum_filter]
      have e : ((hRange F).filter (fun f => kOf s₁ s₂ h₁ h₂ ≠ 0 ∧
          (n : ℤ) ∣ f * kOf s₁ s₂ h₁ h₂)) =
          (hRange F).filter (fun f => (n : ℤ) ∣ f * kOf s₁ s₂ h₁ h₂) := by
        ext f; simp [hk]
      rw [e, Finset.sum_const, nsmul_eq_mul]
      have hc := card_f_dvd_le hF hn (kOf s₁ s₂ h₁ h₂)
      have : (0 : ℝ) ≤ (Nat.gcd s₂ (kOf s₁ s₂ h₁ h₂).natAbs : ℝ) := by positivity
      calc _ ≤ 2 * F * (Nat.gcd n (kOf s₁ s₂ h₁ h₂).natAbs : ℝ) / n *
            (Nat.gcd s₂ (kOf s₁ s₂ h₁ h₂).natAbs : ℝ) := mul_le_mul_of_nonneg_right hc this
        _ = _ := by simp only [Ψ]; ring
    · simp [hk]
  refine hA2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  -- step A3: reorder and fix `k`
  rw [Finset.sum_comm]
  have hA3 : ∀ s₂ ∈ dyadic S, ∑ s₁ ∈ dyadic S, ∑ h₁ ∈ hRange H, ∑ h₂ ∈ hRange H,
      (if kOf s₁ s₂ h₁ h₂ ≠ 0 then Ψ s₂ (kOf s₁ s₂ h₁ h₂) else 0) ≤
      2 * H * T * ∑ k ∈ hRange (4 * H * S), Ψ s₂ k := by
    intro s₂ hs₂
    rw [Finset.sum_comm]
    calc _ ≤ ∑ h₁ ∈ hRange H, T * ∑ k ∈ hRange (4 * H * S), Ψ s₂ k :=
          Finset.sum_le_sum (fun h₁ hh₁ => inner_kfix hS hH hT0 hT (by nlinarith) hs₂ hh₁
            (Ψ s₂) (hΨ s₂))
      _ = (hRange H).card * (T * ∑ k ∈ hRange (4 * H * S), Ψ s₂ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * H * (T * ∑ k ∈ hRange (4 * H * S), Ψ s₂ k) :=
          mul_le_mul_of_nonneg_right (card_hRange_le hH)
            (mul_nonneg hT0 (Finset.sum_nonneg (fun k _ => hΨ s₂ k)))
      _ = _ := by ring
  refine (Finset.sum_le_sum hA3).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hk : ∀ k ∈ hRange (4 * H * S), ∑ s₂ ∈ dyadic S, Ψ s₂ k ≤
      4 * S * T * (Nat.gcd n k.natAbs : ℝ) := by
    intro k hk
    obtain ⟨hk0, hkb⟩ := mem_hRange_bound (by positivity) hk
    have hk' : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
    simp only [Ψ]
    rw [← Finset.sum_mul]
    have h1 := sum_gcd_dyadic_le hS.le hk'
    have h2 := hT k.natAbs hk' (by rw [Nat.cast_natAbs, Int.cast_abs]; linarith)
    have : 4 * S * (k.natAbs.divisors.card : ℝ) ≤ 4 * S * T := by gcongr
    exact mul_le_mul_of_nonneg_right (h1.trans this) (by positivity)
  have hsumk : ∑ k ∈ hRange (4 * H * S), (Nat.gcd n k.natAbs : ℝ) ≤ 8 * H * S * T := by
    have := sum_gcd_hRange_le (H := 4 * H * S) (by positivity) hn
    simp only [Nat.gcd_comm n] 
    have h2 := hT n hn hnL
    calc _ ≤ 2 * (4 * H * S) * (n.divisors.card : ℝ) := this
      _ ≤ 2 * (4 * H * S) * T := by gcongr
      _ = _ := by ring
  calc 2 * H * T * ∑ k ∈ hRange (4 * H * S), ∑ s₂ ∈ dyadic S, Ψ s₂ k
      ≤ 2 * H * T * ∑ k ∈ hRange (4 * H * S), 4 * S * T * (Nat.gcd n k.natAbs : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hk) (by positivity)
    _ = 2 * H * T * (4 * S * T) * ∑ k ∈ hRange (4 * H * S), (Nat.gcd n k.natAbs : ℝ) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ 2 * H * T * (4 * S * T) * (8 * H * S * T) :=
        mul_le_mul_of_nonneg_left hsumk (by positivity)
    _ = 64 * T ^ 3 * H ^ 2 * S ^ 2 := by ring

/-- **Lichtman (5.13).** `∑_{p : n∣y} |b_p|² ≤ 256 T⁵ (4H/S+1) H²S² F/n`. -/
theorem sum_normSq_bYZ_final (l : ℕ → ℂ) (hl : ∀ s, ‖l s‖ ≤ 1) (η : ℤ → ℂ) (hη : ∀ h, ‖η h‖ ≤ 1) (a : ℤ) {S H F L T : ℝ}
    (hS : 0 < S) (hH : 0 ≤ H) (hF : 0 ≤ F) (hT0 : 0 ≤ T)
    (hT : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ L → (m.divisors.card : ℝ) ≤ T)
    (hLz : 4 * S ^ 2 ≤ L) (hLy : F * (4 * H * S) ≤ L) (hL : 4 * H * S ≤ L)
    {n : ℕ} (hn : 0 < n) (hnL : (n : ℝ) ≤ L) (P : Finset (ℤ × ℕ))
    (hP : ∀ p ∈ P, (n : ℤ) ∣ p.1) :
    ∑ p ∈ P, ‖bYZ l η a S H F p‖ ^ 2 ≤
      256 * T ^ 5 * (4 * H / S + 1) * H ^ 2 * S ^ 2 * F / n := by
  refine (sum_normSq_bYZ_le l hl η hη a hS hH hF hT hLz hLy n P hP).trans ?_
  have := sum_kapG_le (F := F) hn hS hH hF hT0 hT hL hnL
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc _ ≤ 2 * T ^ 2 * (4 * H / S + 1) * (2 * F / n * (64 * T ^ 3 * H ^ 2 * S ^ 2)) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by field_simp; ring

end

end Goldbach1745928.V7.Lichtman
