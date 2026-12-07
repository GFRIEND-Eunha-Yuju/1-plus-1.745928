import Goldbach1745928.V7.Transfer.UpperLegalStmt
import Goldbach1745928.V7.Transfer.LowerFLLegal
import Goldbach1745928.V7.Transfer.FactorSplit

/-! E4 for sowon2's (A): proof of `upperPiece_factorable` (as `upperPiece_factorable_proved`). -/

namespace Goldbach1745928.V7.Transfer

/-- Add `κ·(#later entries)` to each entry: makes a weakly decreasing list strictly decreasing. -/
def bump (κ : ℝ) : List ℝ → List ℝ
  | [] => []
  | a :: l => (a + κ * l.length) :: bump κ l

@[simp] theorem bump_length (κ : ℝ) : ∀ l : List ℝ, (bump κ l).length = l.length
  | [] => rfl
  | _ :: l => by simp [bump, bump_length κ l]

theorem bump_ge {κ : ℝ} (hκ : 0 ≤ κ) : ∀ l : List ℝ, List.Forall₂ (· ≤ ·) l (bump κ l)
  | [] => List.Forall₂.nil
  | a :: l => List.Forall₂.cons (by simp; positivity) (bump_ge hκ l)

theorem bump_le {κ : ℝ} (hκ : 0 ≤ κ) : ∀ (l : List ℝ) (L : ℕ), l.length ≤ L →
    List.Forall₂ (· ≤ ·) (bump κ l) (l.map (· + κ * L))
  | [], _, _ => List.Forall₂.nil
  | a :: l, L, hL => by
    simp only [List.length_cons] at hL
    refine List.Forall₂.cons ?_ (bump_le hκ l L (by omega))
    have : (l.length : ℝ) ≤ L := by exact_mod_cast (show l.length ≤ L by omega)
    simp only; nlinarith

theorem mem_bump {κ : ℝ} : ∀ {l : List ℝ} {x : ℝ}, x ∈ bump κ l →
    ∃ b ∈ l, ∃ m : ℕ, m < l.length ∧ x = b + κ * m
  | [], _, h => by simp [bump] at h
  | a :: l, x, h => by
    simp only [bump, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, by simp, l.length, by simp, rfl⟩
    · obtain ⟨b, hb, m, hm, rfl⟩ := mem_bump h
      exact ⟨b, by simp [hb], m, by simp; omega, rfl⟩

theorem bump_pairwise {κ : ℝ} (hκ : 0 < κ) : ∀ {l : List ℝ}, l.Pairwise (· ≥ ·) →
    (bump κ l).Pairwise (· > ·)
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    rw [List.pairwise_cons] at h
    refine List.Pairwise.cons (fun x hx => ?_) (bump_pairwise hκ h.2)
    obtain ⟨b, hb, m, hm, rfl⟩ := mem_bump hx
    have h1 := h.1 b hb
    have : (m : ℝ) < l.length := by exact_mod_cast hm
    nlinarith

/-- Position-wise `≤`-cube tests give `CubeTests`. -/
theorem cubeTests_of_pos : ∀ (l : List ℝ) (test : Bool) (c : ℝ),
    (∀ k (hk : k < l.length), (Even k ↔ test = true) → (l.take k).sum + 3 * l[k] ≤ c) →
    ModulusFactorization.CubeTests id test c l
  | [], _, _, _ => trivial
  | x :: xs, test, c, h => by
    refine ⟨fun ht => by have := h 0 (by simp) (by simp [ht]); simpa using this, ?_⟩
    refine cubeTests_of_pos xs (!test) (c - x) fun k hk hev => ?_
    have := h (k + 1) (by simp; omega) (by
      rw [Nat.even_add_one]; cases test <;> simp_all)
    simp only [List.take_succ_cons, List.sum_cons, List.getElem_cons_succ] at this
    linarith

theorem sum_take_map_add {c : ℝ} (hc : 0 ≤ c) : ∀ (l : List ℝ) (k : ℕ),
    ((l.map (· + c)).take k).sum ≤ (l.take k).sum + k * c
  | [], k => by simp; positivity
  | _ :: _, 0 => by simp
  | a :: l, k + 1 => by
    have := sum_take_map_add hc l k
    simp only [List.map_cons, List.take_succ_cons, List.sum_cons]; push_cast; linarith

theorem forall₂_getElem {l m : List ℝ} (h : List.Forall₂ (· ≤ ·) l m) {k : ℕ}
    (hk : k < l.length) : l[k] ≤ m[k]'(by rw [← h.length_eq]; exact hk) := by
  rw [List.forall₂_iff_get] at h
  exact h.2 k hk _

theorem upperPiece_factorable_proved {δ L zc μ ε : ℝ} {t : List ℝ}
    (hleg : ∀ e : List ℝ, e.Pairwise (· > ·) → (∀ y ∈ e, 0 < y ∧ y < zc) →
      ResidualSupport true (L - t.sum) e → Factorable δ (t ++ e))
    {y : List ℝ} (hy : y.Pairwise (· ≥ ·)) (hpos : ∀ v ∈ y, 0 < v)
    (hz : ∀ v ∈ y, v + ε + μ ≤ zc) (hcube : cubeOKl (L - t.sum - μ) y)
    (hε : 0 < ε) (hεμ : 4 * ε ≤ μ) (hεz : ε + μ ≤ zc) (hcap : 3 * ε + μ ≤ L - t.sum) :
    Factorable δ (t ++ y ++ [ε]) := by
  set cap := L - t.sum with hcapdef
  rcases y with _ | ⟨y0, rest⟩
  · have := hleg [ε] (by simp) (by simp; constructor <;> linarith)
      (by simp only [ResidualSupport, ↓reduceIte, ModulusFactorization.CubeTests, id]
          refine ⟨fun _ => by linarith, trivial⟩)
    simp at this ⊢; exact this
  set j : ℕ := rest.length + 1 with hj
  have hjpos : (0 : ℝ) < j := by positivity
  set c : ℝ := ε / (j + 3) with hc
  have hcpos : 0 < c := by positivity
  have hcj : ((j : ℝ) + 3) * c = ε := by rw [hc]; field_simp
  have hc3 : 3 * c ≤ ε := by nlinarith
  set κ : ℝ := c / j with hκ
  have hκpos : 0 < κ := by positivity
  have hκj : κ * j = c := by rw [hκ]; field_simp
  set y' : List ℝ := (y0 + ε) :: rest with hy'
  set e := bump κ y' with he
  have hlen : y'.length = j := by simp [hy', hj]
  rw [List.pairwise_cons] at hy
  have hy'p : y'.Pairwise (· ≥ ·) :=
    List.Pairwise.cons (fun b hb => by have := hy.1 b hb; linarith) hy.2
  have hge : List.Forall₂ (· ≤ ·) y' e := bump_ge hκpos.le y'
  have hle : List.Forall₂ (· ≤ ·) e (y'.map (· + c)) := by
    have := bump_le hκpos.le y' j hlen.le; rwa [hκj] at this
  have hmem : ∀ x ∈ e, 0 < x ∧ x < zc := by
    intro x hx
    obtain ⟨b, hb, m, hm, rfl⟩ := mem_bump hx
    have hm' : (m : ℝ) ≤ j := by rw [hlen] at hm; exact_mod_cast hm.le
    have hκm : κ * m ≤ c := by rw [← hκj]; exact mul_le_mul_of_nonneg_left hm' hκpos.le
    simp only [hy', List.mem_cons] at hb
    rcases hb with rfl | hb
    · have := hpos y0 (by simp); have := hz y0 (by simp)
      constructor <;> nlinarith
    · have := hpos b (by simp [hb]); have := hz b (by simp [hb])
      constructor <;> nlinarith
  have hres : ResidualSupport true cap e := by
    simp only [ResidualSupport, ↓reduceIte]
    refine cubeTests_of_pos e true cap fun k hk hev => ?_
    have hev' : Even k := by simpa using hev
    have hkj : k < j := by rw [← hlen, hge.length_eq]; exact hk
    have h1 : (e.take k).sum ≤ ((y'.map (· + c)).take k).sum :=
      forall₂_sum_le (List.forall₂_take k hle)
    have h2 := sum_take_map_add hcpos.le y' k
    have h3 := forall₂_getElem hle hk
    simp only [List.getElem_map] at h3
    have hkr : (k : ℝ) + 3 ≤ j + 2 := by
      have : k + 1 ≤ j := hkj; exact_mod_cast (show k + 3 ≤ j + 2 by omega)
    rcases k with _ | k
    · have := hcube 0 (by simp) (by simp)
      simp [hy'] at h3 this
      simp at h1 ⊢; linarith
    · have := hcube (k + 1) (by simp; omega) hev'
      simp only [hy', List.take_succ_cons, List.sum_cons, List.getElem_cons_succ] at h2 h3 this
      push_cast at h2 hkr
      nlinarith
  have hf := hleg e (bump_pairwise hκpos hy'p) hmem hres
  have hf' : Factorable δ (t ++ y') :=
    factorable_mono (List.rel_append (List.forall₂_same.2 fun x _ => le_refl x) hge) hf
  have hf2 : Factorable δ (y0 :: ε :: (t ++ rest)) :=
    factorable_split (factorable_perm List.perm_middle hf')
  refine factorable_perm ?_ hf2
  have p1 : (t ++ (y0 :: rest) ++ [ε]).Perm (y0 :: (t ++ rest ++ [ε])) := by
    simp
  have p2 : (t ++ rest ++ [ε]).Perm (ε :: (t ++ rest)) := List.perm_append_singleton _ _
  exact ((p1.trans (p2.cons y0))).symm

end Goldbach1745928.V7.Transfer
