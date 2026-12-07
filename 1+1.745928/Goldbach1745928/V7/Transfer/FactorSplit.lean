import Goldbach1745928.V7.Transfer.Statement

/-! `Factorable` is invariant under splitting one entry `a + b ↦ a, b`
(both pieces go into the group that held `a + b`). Helper for sowon2's (A). -/

namespace Goldbach1745928.V7.Transfer

private lemma split_perm {x a b : ℝ} {ts P G Q : List ℝ} (hx : x ∈ G)
    (h : (x :: ts).Perm (P ++ G ++ Q)) :
    (a :: b :: ts).Perm (P ++ (a :: b :: G.erase x) ++ Q) := by
  have h1 : (P ++ G ++ Q).Perm (x :: (G.erase x ++ P ++ Q)) := by
    have hG := List.perm_cons_erase hx
    have e1 : (P ++ G ++ Q).Perm (G ++ P ++ Q) := List.perm_append_comm.append_right Q
    have e2 : (G ++ P ++ Q).Perm ((x :: G.erase x) ++ P ++ Q) := (hG.append_right P).append_right Q
    simpa using e1.trans e2
  have hts : ts.Perm (G.erase x ++ P ++ Q) := (List.perm_cons x).1 (h.trans h1)
  have h2 : (a :: b :: (G.erase x ++ P ++ Q)).Perm (P ++ (a :: b :: G.erase x) ++ Q) := by
    have : (a :: b :: (G.erase x ++ P ++ Q)) = (a :: b :: G.erase x) ++ P ++ Q := by simp
    rw [this]
    exact List.perm_append_comm.append_right Q
  exact ((hts.cons b).cons a).trans h2

private lemma split_sum {x a b : ℝ} {G : List ℝ} (hx : x ∈ G) (hab : a + b = x) :
    (a :: b :: G.erase x).sum = G.sum := by
  have := (List.perm_cons_erase hx).sum_eq
  rw [this]; simp [← hab]; ring

theorem factorable_split {δ a b : ℝ} {ts : List ℝ}
    (h : Factorable δ ((a + b) :: ts)) : Factorable δ (a :: b :: ts) := by
  intro u hu1 hu2
  obtain ⟨A, B, C, hp, hf⟩ := h u hu1 hu2
  have hm : a + b ∈ A ++ B ++ C := hp.subset (List.mem_cons_self ..)
  simp only [List.mem_append] at hm
  rcases hm with (hA | hB) | hC
  · refine ⟨a :: b :: A.erase (a + b), B, C, ?_, ?_⟩
    · simpa using split_perm (a := a) (b := b) (P := []) hA (by simpa using hp)
    · rwa [split_sum hA rfl]
  · refine ⟨A, a :: b :: B.erase (a + b), C, split_perm (a := a) (b := b) hB hp, ?_⟩
    rwa [split_sum hB rfl]
  · refine ⟨A, B, a :: b :: C.erase (a + b), ?_, ?_⟩
    · simpa using split_perm (a := a) (b := b) (P := A ++ B) (Q := []) hC (by simpa using hp)
    · rwa [split_sum hC rfl]

/-- `Factorable` only depends on the multiset of entries. -/
theorem factorable_perm {δ : ℝ} {ts ts' : List ℝ} (hp : ts.Perm ts')
    (h : Factorable δ ts) : Factorable δ ts' := by
  intro u hu1 hu2
  obtain ⟨A, B, C, hq, hf⟩ := h u hu1 hu2
  exact ⟨A, B, C, hp.symm.trans hq, hf⟩

end Goldbach1745928.V7.Transfer
