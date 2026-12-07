import Goldbach1745928.V7.Lichtman.Lemma51Count

/-!
# Lemma 5.1, step 4a: from `o = (q,r₁,r₂,s₂,n₁,n₂)` to `(f, b, c) = (f, n₂r₁, n₁r₂s₂)`.

Each fibre of `o ↦ (f,b,c)` on the support has at most `τ(b) τ(c)²` elements
(`n₂ ∣ b` determines `r₁`; `n₁, r₂ ∣ c` determine `s₂`; `n₁ - n₂ = fdq`, `f ≠ 0` determines `q`).
-/

namespace Goldbach1745928.V7.Lichtman

open Finset Real

noncomputable section

open scoped Classical

/-- `o ↦ (f, n₂r₁, n₁r₂s₂)`. -/
def fbc (d : ℕ) (o : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℤ × ℕ × ℕ :=
  (fOf d o.1 o.2.2.2.2.1 o.2.2.2.2.2, o.2.2.2.2.2 * o.2.1, o.2.2.2.2.1 * o.2.2.1 * o.2.2.2.1)

theorem fiber_card_le (d : ℕ) (hd : 0 < d) (O : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hO : ∀ o ∈ O, 0 < o.2.1 ∧ 0 < o.2.2.1 ∧ 0 < o.2.2.2.1 ∧ 0 < o.2.2.2.2.1 ∧
      0 < o.2.2.2.2.2 ∧ o.2.2.2.2.1 ≠ o.2.2.2.2.2 ∧
      ((d * o.1 : ℕ) : ℤ) ∣ (o.2.2.2.2.1 : ℤ) - o.2.2.2.2.2)
    (t : ℤ × ℕ × ℕ) :
    ((O.filter (fun o => fbc d o = t)).card : ℝ) ≤
      (t.2.1.divisors.card : ℝ) * (t.2.2.divisors.card : ℝ) ^ 2 := by
  obtain ⟨f, b, c⟩ := t
  have hmaps : ∀ o ∈ O.filter (fun o => fbc d o = (f, b, c)),
      (o.2.2.2.2.2, o.2.2.2.2.1, o.2.2.1) ∈ b.divisors ×ˢ c.divisors ×ˢ c.divisors := by
    intro o ho
    obtain ⟨ho, he⟩ := Finset.mem_filter.mp ho
    obtain ⟨h1, h2, h3, h4, h5, -, -⟩ := hO o ho
    simp only [fbc, Prod.mk.injEq] at he
    obtain ⟨-, hb, hc⟩ := he
    simp only [Finset.mem_product, Nat.mem_divisors]
    refine ⟨⟨⟨o.2.1, hb.symm⟩, ?_⟩, ⟨⟨o.2.2.1 * o.2.2.2.1, by rw [← hc]; ring⟩, ?_⟩,
      ⟨⟨o.2.2.2.2.1 * o.2.2.2.1, by rw [← hc]; ring⟩, ?_⟩⟩
    · rw [← hb]; positivity
    all_goals rw [← hc]; positivity
  have hinj : Set.InjOn (fun o : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => (o.2.2.2.2.2, o.2.2.2.2.1, o.2.2.1))
      (O.filter (fun o => fbc d o = (f, b, c))) := by
    rintro ⟨q, r₁, r₂, s₂, n₁, n₂⟩ ho ⟨q', r₁', r₂', s₂', n₁', n₂'⟩ ho' he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    obtain ⟨ho, hf⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ho)
    obtain ⟨ho', hf'⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ho')
    obtain ⟨p1, p2, p3, p4, p5, hne, hdv⟩ := hO _ ho
    obtain ⟨p1', p2', p3', p4', p5', -, hdv'⟩ := hO _ ho'
    simp only [fbc, Prod.mk.injEq] at hf hf'
    obtain ⟨ff, fb, fc⟩ := hf
    obtain ⟨ff', fb', fc'⟩ := hf'
    have er₁ : r₁ = r₁' := Nat.eq_of_mul_eq_mul_left p5 (fb.trans fb'.symm)
    have es₂ : s₂ = s₂' := Nat.eq_of_mul_eq_mul_left (by positivity) (fc.trans fc'.symm)
    have eq : q = q' := by
      have hf0 : fOf d q n₁ n₂ ≠ 0 := by
        intro h0
        unfold fOf at h0
        have := Int.ediv_mul_cancel hdv
        rw [h0, zero_mul] at this
        exact hne (by omega)
      have e1 := Int.ediv_mul_cancel hdv
      have e2 := Int.ediv_mul_cancel hdv'
      unfold fOf at ff ff' hf0
      rw [ff] at e1 hf0; rw [ff'] at e2
      have : (f : ℤ) * ((d * q : ℕ) : ℤ) = f * ((d * q' : ℕ) : ℤ) := e1.trans e2.symm
      have := mul_left_cancel₀ hf0 this
      have : d * q = d * q' := by exact_mod_cast this
      exact Nat.eq_of_mul_eq_mul_left hd this
    rw [er₁, es₂, eq]
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product, Finset.card_product] at this
  calc _ ≤ ((b.divisors.card * (c.divisors.card * c.divisors.card) : ℕ) : ℝ) := by
        exact_mod_cast this
    _ = _ := by push_cast; ring

/-- **Fibre bound.** For `F ≥ 0`, `∑_{o∈O} F(fbc o) ≤ ∑_{t ∈ fbc(O)} τ(b)τ(c)² F(t)`. -/
theorem sum_le_fiber (d : ℕ) (hd : 0 < d) (O : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ))
    (hO : ∀ o ∈ O, 0 < o.2.1 ∧ 0 < o.2.2.1 ∧ 0 < o.2.2.2.1 ∧ 0 < o.2.2.2.2.1 ∧
      0 < o.2.2.2.2.2 ∧ o.2.2.2.2.1 ≠ o.2.2.2.2.2 ∧
      ((d * o.1 : ℕ) : ℤ) ∣ (o.2.2.2.2.1 : ℤ) - o.2.2.2.2.2)
    (F : ℤ × ℕ × ℕ → ℝ) (hF : ∀ t, 0 ≤ F t) :
    ∑ o ∈ O, F (fbc d o) ≤
      ∑ t ∈ O.image (fbc d),
        (t.2.1.divisors.card : ℝ) * (t.2.2.divisors.card : ℝ) ^ 2 * F t := by
  rw [Finset.sum_comp]
  refine Finset.sum_le_sum (fun t _ => ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (fiber_card_le d hd O hO t) (hF t)

end

end Goldbach1745928.V7.Lichtman
