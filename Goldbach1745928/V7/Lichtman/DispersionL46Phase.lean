import Goldbach1745928.V7.Lichtman.Lemma51CS
import Goldbach1745928.V7.Lichtman.DispersionAbel

/-!
# Lemma 4.6, step 1: the phase of `E₃` (Bezout)

For `u₀ = qdρ₁`, `ρ₂ = s₂r₂`, `c = n₁r₂s₂` and `n₁ - n₂ = f·dq`:
`e(ah·\overline{n₁ρ₂}/u₀ + ah·\overline{n₂u₀}/ρ₂)
   = e(ahf·\overline{n₂r₁s₁}/c) · e(ah/(u₀ρ₂n₁))`.
The second factor is NOT negligible for `|a| ≫ x` (math issue logged in `notes/sinb2.md`);
it is kept and removed later by partial summation.
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

theorem natCast_mul_invMod_eq_one {u v : ℕ} (hv : 0 < v) (h : u.Coprime v) :
    ((u : ZMod v) * (invMod u v : ZMod v)) = 1 := by
  have := invMod_spec hv h
  push_cast at this
  exact this

/-- `ρ₂ ∣ X·\overline{X} - 1` gives `n₁ρ₂ ∣ n₁X\overline{X} - n₁`. -/
theorem zmod_mul_invMod_of_dvd {n₁ ρ X : ℕ} (hρ : 0 < ρ) (h : X.Coprime ρ) :
    ((n₁ : ZMod (n₁ * ρ)) * (invMod X ρ : ZMod (n₁ * ρ)) * (X : ZMod (n₁ * ρ))) =
      (n₁ : ZMod (n₁ * ρ)) := by
  have h1 := natCast_mul_invMod_eq_one hρ h
  have hd : (ρ : ℤ) ∣ (X : ℤ) * (invMod X ρ : ℤ) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h1]; ring
  have hd' : ((n₁ * ρ : ℕ) : ℤ) ∣ (n₁ : ℤ) * ((X : ℤ) * (invMod X ρ : ℤ) - 1) := by
    push_cast
    exact mul_dvd_mul_left _ hd
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (n₁ * ρ)).mpr hd'
  push_cast at this
  linear_combination this

/-- The key congruence modulo `c = n₁ρ₂`:
`-\overline{u₀} + n₁ \overline{X}^{(ρ₂)} ≡ f \overline{n₂r₁s₁}` with `X = n₂u₀`, `u₀ = qdρ₁`. -/
theorem e3_zmod_key (q d s₁ r₁ s₂ r₂ n₁ n₂ : ℕ) (f : ℤ)
    (_hq : 0 < q) (_hd : 0 < d) (_hs₁ : 0 < s₁) (_hr₁ : 0 < r₁) (hs₂ : 0 < s₂) (hr₂ : 0 < r₂)
    (hn₁ : 0 < n₁)
    (hc12 : (s₂ * r₂).Coprime (q * d * (s₁ * r₁)))
    (hcn1 : n₁.Coprime (n₂ * q * d * (s₁ * r₁)))
    (hcn2 : n₂.Coprime (n₁ * q * d * (s₂ * r₂)))
    (hf : (n₁ : ℤ) - n₂ = f * ((d * q : ℕ) : ℤ)) :
    ((-((invMod (q * d * (s₁ * r₁)) (n₁ * r₂ * s₂) : ℕ) : ℤ) +
        (n₁ : ℤ) * ((invMod (n₂ * q * d * (s₁ * r₁)) (s₂ * r₂) : ℕ) : ℤ) : ℤ) :
        ZMod (n₁ * r₂ * s₂)) =
      ((f * ((invMod (n₂ * r₁ * s₁) (n₁ * r₂ * s₂) : ℕ) : ℤ) : ℤ) : ZMod (n₁ * r₂ * s₂)) := by
  set c := n₁ * r₂ * s₂ with hc
  have hc0 : 0 < c := by positivity
  have hcρ : c = n₁ * (s₂ * r₂) := by rw [hc]; ring
  -- coprimality facts
  have hu₀n : (q * d * (s₁ * r₁)).Coprime n₁ := by
    have := hcn1.symm
    exact Nat.Coprime.coprime_dvd_left ⟨n₂, by ring⟩ this
  have hu₀ρ : (q * d * (s₁ * r₁)).Coprime (s₂ * r₂) := hc12.symm
  have hu₀c : (q * d * (s₁ * r₁)).Coprime c := by
    rw [hcρ]; exact Nat.Coprime.mul_right hu₀n hu₀ρ
  have hn₂n₁ : n₂.Coprime n₁ := Nat.Coprime.coprime_dvd_right ⟨q * d * (s₂ * r₂), by ring⟩ hcn2
  have hn₂ρ : n₂.Coprime (s₂ * r₂) :=
    Nat.Coprime.coprime_dvd_right ⟨n₁ * q * d, by ring⟩ hcn2
  have hn₂c : n₂.Coprime c := by rw [hcρ]; exact Nat.Coprime.mul_right hn₂n₁ hn₂ρ
  have hXρ : (n₂ * q * d * (s₁ * r₁)).Coprime (s₂ * r₂) := by
    have : n₂ * q * d * (s₁ * r₁) = n₂ * (q * d * (s₁ * r₁)) := by ring
    rw [this]; exact Nat.Coprime.mul_left hn₂ρ hu₀ρ
  have hXc : (n₂ * q * d * (s₁ * r₁)).Coprime c := by
    have : n₂ * q * d * (s₁ * r₁) = n₂ * (q * d * (s₁ * r₁)) := by ring
    rw [this]; exact Nat.Coprime.mul_left hn₂c hu₀c
  have hbc : (n₂ * r₁ * s₁).Coprime c := by
    have h' : (n₂ * r₁ * s₁) ∣ n₂ * q * d * (s₁ * r₁) := ⟨q * d, by ring⟩
    exact Nat.Coprime.coprime_dvd_left h' hXc
  have e1 := natCast_mul_invMod_eq_one hc0 hu₀c
  have e3 := natCast_mul_invMod_eq_one hc0 hbc
  have e2 : ((n₁ : ZMod c) * (invMod (n₂ * q * d * (s₁ * r₁)) (s₂ * r₂) : ZMod c) *
      ((n₂ * q * d * (s₁ * r₁) : ℕ) : ZMod c)) = (n₁ : ZMod c) := by
    have := zmod_mul_invMod_of_dvd (n₁ := n₁) (by positivity) hXρ
    rw [← hcρ] at this
    exact this
  have hfz : ((n₁ : ZMod c) - n₂) = (f : ZMod c) * ((d * q : ℕ) : ZMod c) := by
    have := congrArg (fun z : ℤ => (z : ZMod c)) hf
    push_cast at this ⊢
    exact this
  -- multiply by the unit `X`
  have hXu : IsUnit ((n₂ * q * d * (s₁ * r₁) : ℕ) : ZMod c) :=
    (ZMod.unitOfCoprime _ hXc).isUnit
  apply hXu.mul_right_cancel
  push_cast at e1 e2 e3 hfz ⊢
  linear_combination (-(n₂ : ZMod c)) * e1 + e2 - (f * (d * q : ZMod c)) * e3 + hfz

/-- **Lemma 4.6, phase identity.** -/
theorem e3_phase (a h f : ℤ) (q d s₁ r₁ s₂ r₂ n₁ n₂ : ℕ)
    (hq : 0 < q) (hd : 0 < d) (hs₁ : 0 < s₁) (hr₁ : 0 < r₁) (hs₂ : 0 < s₂) (hr₂ : 0 < r₂)
    (hn₁ : 0 < n₁)
    (hc12 : (s₂ * r₂).Coprime (q * d * (s₁ * r₁)))
    (hcn1 : n₁.Coprime (n₂ * q * d * (s₁ * r₁)))
    (hcn2 : n₂.Coprime (n₁ * q * d * (s₂ * r₂)))
    (hf : (n₁ : ℤ) - n₂ = f * ((d * q : ℕ) : ℤ)) :
    eC ((a : ℝ) * h * (invMod (n₁ * (s₂ * r₂)) (q * d * (s₁ * r₁)) : ℝ) /
          ((q * d * (s₁ * r₁) : ℕ) : ℝ) +
        (a : ℝ) * h * (invMod (n₂ * q * d * (s₁ * r₁)) (s₂ * r₂) : ℝ) / ((s₂ * r₂ : ℕ) : ℝ)) =
      eC ((a : ℝ) * h * f * (invMod (n₂ * r₁ * s₁) (n₁ * r₂ * s₂) : ℝ) /
          ((n₁ * r₂ * s₂ : ℕ) : ℝ)) *
        eC ((a : ℝ) * h / (((q * d * (s₁ * r₁) * (s₂ * r₂) : ℕ) : ℝ) * n₁)) := by
  have key := e3_zmod_key q d s₁ r₁ s₂ r₂ n₁ n₂ f hq hd hs₁ hr₁ hs₂ hr₂ hn₁ hc12 hcn1 hcn2 hf
  set u₀ := q * d * (s₁ * r₁) with hu₀
  set c := n₁ * r₂ * s₂ with hc
  have hc0 : 0 < c := by positivity
  have hu0 : 0 < u₀ := by positivity
  have hcρ : n₁ * (s₂ * r₂) = c := by rw [hc]; ring
  have hu₀n : u₀.Coprime n₁ := Nat.Coprime.coprime_dvd_left ⟨n₂, by rw [hu₀]; ring⟩ hcn1.symm
  have hcop : (n₁ * (s₂ * r₂)).Coprime u₀ := Nat.Coprime.mul_left hu₀n.symm hc12
  obtain ⟨k, hk⟩ := bezout_reciprocity (by positivity : 0 < n₁ * (s₂ * r₂)) hu0 hcop
  rw [hcρ] at hk
  rw [hcρ]
  set I₀ := invMod c u₀
  set I₁ := invMod u₀ c
  set I₂ := invMod (n₂ * q * d * (s₁ * r₁)) (s₂ * r₂)
  set I₃ := invMod (n₂ * r₁ * s₁) c
  have hcR : (c : ℝ) = (n₁ : ℝ) * ((s₂ * r₂ : ℕ) : ℝ) := by rw [← hcρ]; push_cast; ring
  have hPR : (((u₀ * (s₂ * r₂) : ℕ) : ℝ) * n₁) = (c : ℝ) * u₀ := by rw [hcR]; push_cast; ring
  have hρ0 : (0 : ℝ) < ((s₂ * r₂ : ℕ) : ℝ) := by positivity
  have hn0 : (0 : ℝ) < n₁ := by positivity
  have hcpos : (0 : ℝ) < c := by positivity
  have hupos : (0 : ℝ) < u₀ := by positivity
  have hsplit : (a : ℝ) * h * (I₀ : ℝ) / (u₀ : ℝ) + (a : ℝ) * h * (I₂ : ℝ) / ((s₂ * r₂ : ℕ) : ℝ) =
      ((a : ℝ) * h / (((u₀ * (s₂ * r₂) : ℕ) : ℝ) * n₁) +
        (((a * h * (-(I₁ : ℤ) + (n₁ : ℤ) * (I₂ : ℤ)) : ℤ) : ℝ) / (c : ℝ))) + ((a * h * k : ℤ) : ℝ) := by
    have hI₀ : (I₀ : ℝ) / u₀ = 1 / ((c : ℝ) * u₀) + k - (I₁ : ℝ) / c := by linarith
    have e1 : (a : ℝ) * h * (I₀ : ℝ) / (u₀ : ℝ) = (a : ℝ) * h * ((I₀ : ℝ) / u₀) := by ring
    rw [e1, hI₀, hPR]
    push_cast
    field_simp
    rw [hcR]
    push_cast
    ring
  rw [hsplit, eC_add_int, eC_add, mul_comm]
  congr 1
  rw [show (a : ℝ) * h * f * (I₃ : ℝ) = ((a * h * (f * (I₃ : ℤ)) : ℤ) : ℝ) by push_cast; ring]
  apply eC_div_congr hc0
  push_cast at key ⊢
  rw [key]

end

end Goldbach1745928.V7.Lichtman
