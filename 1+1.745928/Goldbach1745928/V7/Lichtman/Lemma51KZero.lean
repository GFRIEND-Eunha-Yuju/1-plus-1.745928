import Goldbach1745928.V7.Lichtman.Lemma51Group
import Goldbach1745928.V7.Lichtman.Lemma44Bilinear

/-!
# Lemma 5.1, step 7: counting for `k = 0` (Lichtman p. 17)

`#{(s₁,s₂,h₁,h₂) : h₁s₂ = h₂s₁} ≤ 4H ∑_{s₁∼S} τ(s₁)`.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- `#{h ∈ hRange H : d ∣ h} ≤ 2H/d`. -/
theorem card_hRange_dvd_le {H : ℝ} (hH : 0 ≤ H) {d : ℕ} (hd : 0 < d) :
    (((hRange H).filter (fun h => (d : ℤ) ∣ h)).card : ℝ) ≤ 2 * H / d := by
  set K := ⌊H⌋₊
  have hsub : (hRange H).filter (fun h => (d : ℤ) ∣ h) ⊆
      ((Finset.Icc 1 (K / d)).image (fun m : ℕ => ((d * m : ℕ) : ℤ))) ∪
      ((Finset.Icc 1 (K / d)).image (fun m : ℕ => -((d * m : ℕ) : ℤ))) := by
    intro h hh
    obtain ⟨hh, ⟨m, rfl⟩⟩ := Finset.mem_filter.mp hh
    unfold hRange at hh
    obtain ⟨hI, hne⟩ := Finset.mem_filter.mp hh
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hI
    have hm0 : m ≠ 0 := by rintro rfl; simp at hne
    rcases lt_or_gt_of_ne hm0 with hm | hm
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m.natAbs, ?_, ?_⟩)
      · refine Finset.mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le hd).mpr ?_⟩
        have : (d : ℤ) * m ≥ -(K : ℤ) := h1
        have : (d : ℤ) * (-m) ≤ K := by linarith
        have e : ((m.natAbs * d : ℕ) : ℤ) = d * (-m) := by
          push_cast; rw [abs_of_neg hm]; ring
        omega
      · push_cast; rw [abs_of_neg hm]; ring
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨m.natAbs, ?_, ?_⟩)
      · refine Finset.mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le hd).mpr ?_⟩
        have e : ((m.natAbs * d : ℕ) : ℤ) = d * m := by
          push_cast; rw [abs_of_pos hm]; ring
        omega
      · push_cast; rw [abs_of_pos hm]
  have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h1 := Finset.card_image_le (s := Finset.Icc 1 (K / d)) (f := fun m : ℕ => ((d * m : ℕ) : ℤ))
  have h2 := Finset.card_image_le (s := Finset.Icc 1 (K / d))
    (f := fun m : ℕ => -((d * m : ℕ) : ℤ))
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h1 h2
  have : ((((hRange H).filter (fun h => (d : ℤ) ∣ h)).card : ℕ) : ℝ) ≤ ((K / d + K / d : ℕ) : ℝ) := by
    exact_mod_cast hc.trans (Nat.add_le_add h1 h2)
  refine this.trans ?_
  have hKd : ((K / d : ℕ) : ℝ) ≤ H / d := by
    rw [le_div_iff₀ (by exact_mod_cast hd)]
    have : (K / d) * d ≤ K := Nat.div_mul_le_self K d
    have hK : (K : ℝ) ≤ H := Nat.floor_le hH
    calc ((K / d : ℕ) : ℝ) * d = (((K / d) * d : ℕ) : ℝ) := by push_cast; ring
      _ ≤ K := by exact_mod_cast this
      _ ≤ H := hK
  push_cast
  have : 2 * H / (d : ℝ) = H / d + H / d := by ring
  linarith

/-- `∑_{h ∈ hRange H} (h, s) ≤ 2H τ(s)`. -/
theorem sum_gcd_hRange_le {H : ℝ} (hH : 0 ≤ H) {s : ℕ} (hs : 0 < s) :
    ∑ h ∈ hRange H, ((Nat.gcd h.natAbs s : ℕ) : ℝ) ≤ 2 * H * s.divisors.card := by
  have hg : ∀ h ∈ hRange H, ((Nat.gcd h.natAbs s : ℕ) : ℝ) ≤
      ∑ d ∈ s.divisors, if (d : ℤ) ∣ h then (d : ℝ) else 0 := by
    intro h _
    have hmem : Nat.gcd h.natAbs s ∈ s.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hs.ne'⟩
    have hdv : ((Nat.gcd h.natAbs s : ℕ) : ℤ) ∣ h :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    calc ((Nat.gcd h.natAbs s : ℕ) : ℝ) =
          if ((Nat.gcd h.natAbs s : ℕ) : ℤ) ∣ h then ((Nat.gcd h.natAbs s : ℕ) : ℝ) else 0 := by
          rw [if_pos hdv]
      _ ≤ _ := Finset.single_le_sum (f := fun d : ℕ => if (d : ℤ) ∣ h then (d : ℝ) else 0)
          (fun d _ => by split_ifs <;> positivity) hmem
  refine (Finset.sum_le_sum hg).trans ?_
  rw [Finset.sum_comm]
  calc ∑ d ∈ s.divisors, ∑ h ∈ hRange H, (if (d : ℤ) ∣ h then (d : ℝ) else 0)
      ≤ ∑ d ∈ s.divisors, 2 * H := by
        refine Finset.sum_le_sum (fun d hd => ?_)
        have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have := card_hRange_dvd_le hH hd0
        have hd' : (0 : ℝ) < d := by exact_mod_cast hd0
        calc _ ≤ 2 * H / d * d := mul_le_mul_of_nonneg_right this hd'.le
          _ = 2 * H := by field_simp
    _ = 2 * H * s.divisors.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem sum_h2_kzero_le (s₁ s₂ : ℕ) (hs₁ : 0 < s₁) (h₁ : ℤ) (H : ℝ) :
    ∑ h₂ ∈ hRange H, (if kOf s₁ s₂ h₁ h₂ = 0 then (1 : ℝ) else 0) ≤
      if (s₁ : ℤ) ∣ h₁ * s₂ then 1 else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
  have hsub : (hRange H).filter (fun h₂ => kOf s₁ s₂ h₁ h₂ = 0) ⊆
      if (s₁ : ℤ) ∣ h₁ * s₂ then {h₁ * s₂ / s₁} else ∅ := by
    intro h₂ hh
    have hk := (Finset.mem_filter.mp hh).2
    unfold kOf at hk
    have e : h₁ * s₂ = h₂ * s₁ := by linarith
    have hdv : (s₁ : ℤ) ∣ h₁ * s₂ := ⟨h₂, by rw [e]; ring⟩
    rw [if_pos hdv, Finset.mem_singleton, e,
      Int.mul_ediv_cancel _ (by exact_mod_cast hs₁.ne')]
  have := Finset.card_le_card hsub
  split_ifs at this ⊢ <;> simp at this ⊢ <;> exact_mod_cast this

theorem sum_s2_dvd_le {S : ℝ} (hS : 1 ≤ S) (s₁ : ℕ) (hs₁ : S < s₁) (h₁ : ℤ) :
    ∑ s₂ ∈ dyadic S, (if (s₁ : ℤ) ∣ h₁ * s₂ then (1 : ℝ) else 0) ≤
      3 * (Nat.gcd h₁.natAbs s₁ : ℝ) := by
  set g := Nat.gcd h₁.natAbs s₁
  have hs0 : 0 < s₁ := by have : (0 : ℝ) < s₁ := by linarith
                          exact_mod_cast this
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hs0
  set m := s₁ / g
  have hm0 : 0 < m := Nat.div_pos (Nat.gcd_le_right _ hs0) hg0
  have hsub : ∀ s₂ ∈ dyadic S, (s₁ : ℤ) ∣ h₁ * s₂ → s₂ ≡ 0 [MOD m] := by
    intro s₂ _ hd
    have hd' : s₁ ∣ h₁.natAbs * s₂ := by
      have := Int.natAbs_dvd_natAbs.mpr hd
      simpa [Int.natAbs_mul] using this
    have hcop : Nat.Coprime (s₁ / g) (h₁.natAbs / g) :=
      Nat.coprime_div_gcd_div_gcd hg0 |>.symm
    have h2 : s₁ / g ∣ (h₁.natAbs / g) * s₂ := by
      obtain ⟨u, hu⟩ := Nat.gcd_dvd_right h₁.natAbs s₁
      obtain ⟨v, hv⟩ := Nat.gcd_dvd_left h₁.natAbs s₁
      have e1 : s₁ / g = u := by rw [hu, Nat.mul_div_cancel_left _ hg0]
      have e2 : h₁.natAbs / g = v := by rw [hv, Nat.mul_div_cancel_left _ hg0]
      rw [e1, e2]
      have : g * u ∣ g * (v * s₂) := by rw [← mul_assoc, ← hv, ← hu]; exact hd'
      exact Nat.dvd_of_mul_dvd_mul_left hg0 this
    exact (Nat.modEq_zero_iff_dvd.mpr (hcop.dvd_of_dvd_mul_left h2))
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_one]
  have hc : ((dyadic S).filter (fun s₂ : ℕ => (s₁ : ℤ) ∣ h₁ * (s₂ : ℤ))).card ≤
      ((dyadic S).filter (fun s₂ => s₂ ≡ 0 [MOD m])).card :=
    Finset.card_le_card (fun s₂ hs => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hs).1, hsub s₂ (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2⟩)
  have hb : (((dyadic S).filter (fun s₂ => s₂ ≡ 0 [MOD m])).card : ℝ) ≤ (S + 1) / m + 1 := by
    unfold dyadic
    rcases le_total ⌊S⌋₊ ⌊2 * S⌋₊ with h | h
    · refine (card_Ioc_filter_modEq_le _ _ m 0 hm0 h).trans ?_
      have h1 : (⌊2 * S⌋₊ : ℝ) ≤ 2 * S := Nat.floor_le (by linarith)
      have h2 : S < (⌊S⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one S
      have : ((⌊2 * S⌋₊ : ℝ) - ⌊S⌋₊) / m ≤ (S + 1) / m :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      linarith
    · rw [Finset.Ioc_eq_empty (by omega)]; simp; positivity
  have hgm : (s₁ : ℝ) = g * m := by
    have : s₁ = g * m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    exact_mod_cast this
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg0
  have hm1 : (0 : ℝ) < m := by exact_mod_cast hm0
  have : (S + 1) / m ≤ 2 * g := by
    rw [div_le_iff₀ hm1]
    nlinarith
  calc ((((dyadic S).filter (fun s₂ : ℕ => (s₁ : ℤ) ∣ h₁ * (s₂ : ℤ))).card : ℕ) : ℝ)
      ≤ (S + 1) / m + 1 := (Nat.cast_le.mpr hc).trans hb
    _ ≤ 3 * g := by linarith

/-- **The `k = 0` count.** -/
theorem kzero_count_le {S H : ℝ} (hS : 1 ≤ S) (hH : 0 ≤ H) :
    ∑ s₁ ∈ dyadic S, ∑ s₂ ∈ dyadic S, ∑ h₁ ∈ hRange H, ∑ h₂ ∈ hRange H,
        (if kOf s₁ s₂ h₁ h₂ = 0 then (1 : ℝ) else 0) ≤
      6 * H * ∑ s₁ ∈ dyadic S, (s₁.divisors.card : ℝ) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum (fun s₁ hs₁ => ?_)
  have hs := (mem_dyadic (by linarith)).mp hs₁
  have hs0 : 0 < s₁ := by have : (0 : ℝ) < s₁ := by linarith [hs.1]
                          exact_mod_cast this
  rw [Finset.sum_comm]
  calc ∑ h₁ ∈ hRange H, ∑ s₂ ∈ dyadic S, ∑ h₂ ∈ hRange H,
        (if kOf s₁ s₂ h₁ h₂ = 0 then (1 : ℝ) else 0)
      ≤ ∑ h₁ ∈ hRange H, 3 * (Nat.gcd h₁.natAbs s₁ : ℝ) := by
        refine Finset.sum_le_sum (fun h₁ _ => ?_)
        refine (Finset.sum_le_sum (fun s₂ _ => sum_h2_kzero_le s₁ s₂ hs0 h₁ H)).trans ?_
        exact sum_s2_dvd_le hS s₁ hs.1 h₁
    _ = 3 * ∑ h₁ ∈ hRange H, (Nat.gcd h₁.natAbs s₁ : ℝ) := by rw [Finset.mul_sum]
    _ ≤ 3 * (2 * H * s₁.divisors.card) := by
        gcongr; exact sum_gcd_hRange_le hH hs0
    _ = _ := by ring

/-- `n ∣ fk ⇒ n/(n,k) ∣ f`. -/
theorem div_gcd_dvd_of_dvd_mul {n : ℕ} (hn : 0 < n) {f k : ℤ} (h : (n : ℤ) ∣ f * k) :
    ((n / Nat.gcd n k.natAbs : ℕ) : ℤ) ∣ f := by
  set g := Nat.gcd n k.natAbs
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left n k.natAbs
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right n k.natAbs
  have e1 : n / g = u := by rw [hu, Nat.mul_div_cancel_left _ hg0]
  have hcop : Nat.Coprime u v := by
    have := Nat.coprime_div_gcd_div_gcd (m := n) (n := k.natAbs) hg0
    rwa [e1, show k.natAbs / g = v by rw [hv, Nat.mul_div_cancel_left _ hg0]] at this
  rw [e1]
  have hd : n ∣ f.natAbs * k.natAbs := by
    have := Int.natAbs_dvd_natAbs.mpr h
    simpa [Int.natAbs_mul] using this
  have : g * u ∣ g * (f.natAbs * v) := by
    rw [mul_left_comm, ← hv, ← hu]; exact hd
  have h2 := Nat.dvd_of_mul_dvd_mul_left hg0 this
  exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_right h2)

/-- `#{f ∈ hRange F : n ∣ fk} ≤ 2F (n,k)/n`. -/
theorem card_f_dvd_le {F : ℝ} (hF : 0 ≤ F) {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (((hRange F).filter (fun f => (n : ℤ) ∣ f * k)).card : ℝ) ≤
      2 * F * (Nat.gcd n k.natAbs : ℝ) / n := by
  set g := Nat.gcd n k.natAbs
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hn
  have hd0 : 0 < n / g := Nat.div_pos (Nat.gcd_le_left _ hn) hg0
  have hsub : (hRange F).filter (fun f => (n : ℤ) ∣ f * k) ⊆
      (hRange F).filter (fun f => ((n / g : ℕ) : ℤ) ∣ f) :=
    fun f hf => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1,
      div_gcd_dvd_of_dvd_mul hn (Finset.mem_filter.mp hf).2⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ((card_hRange_dvd_le hF hd0).trans ?_)
  have hng : ((n / g : ℕ) : ℝ) = n / g := by
    rw [Nat.cast_div (Nat.gcd_dvd_left _ _) (by exact_mod_cast hg0.ne')]
  rw [hng]
  have : (0 : ℝ) < g := by exact_mod_cast hg0
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_div_eq_mul_div]

end

end Goldbach1745928.V7.Lichtman
