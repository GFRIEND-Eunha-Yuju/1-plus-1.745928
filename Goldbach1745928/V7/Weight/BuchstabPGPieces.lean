import Goldbach1745928.V7.Weight.BuchstabPGAff

/-!
# Scaled affine pieces of `v`, `w` (eunha2, pair gain)

With `S = pgL·pgM`: `S·capV1(p x + q y + r u) = min (min v₀ v₁) v₂` (`azR`), and
`S·capW x y (9/100)`, `S·capW x (9/100) y` as `psi` of the min of three pieces.
-/

namespace Goldbach1745928.V7.Weight

noncomputable def pgS : ℝ := (pgL : ℝ) * pgM

theorem pgS_eq : pgS = 2136576000000 := by norm_num [pgS, pgL, pgM]

def vp0Z (p q r : ℤ) : AZ := (1068288000000, 13353600 * p, 13353600 * q, 13353600 * r)
def vp1Z (p q r : ℤ) : AZ := (1753088000000, -23283200 * p, -23283200 * q, -23283200 * r)
def vp2Z (p q r : ℤ) : AZ := (1902888000000, -40060800 * p, -40060800 * q, -40060800 * r)
def vpZ (p q r : ℤ) : List AZ := [vp0Z p q r, vp1Z p q r, vp2Z p q r]

theorem capV1_vpZ {p q r : ℤ} {x y u t : ℝ} (ht : t = p * x + q * y + r * u) :
    pgS * capV1 t = min (min (azR (vp0Z p q r) x y u) (azR (vp1Z p q r) x y u))
      (azR (vp2Z p q r) x y u) := by
  subst ht
  unfold capV1
  rw [pgS_eq, mul_min_of_nonneg _ _ (by norm_num), mul_min_of_nonneg _ _ (by norm_num)]
  simp only [azR, vp0Z, vp1Z, vp2Z, pgM]; push_cast
  congr 1; congr 1
  all_goals ring

theorem capV1_le_vpZ {p q r : ℤ} {x y u t : ℝ} (ht : t = p * x + q * y + r * u) :
    ∀ a ∈ vpZ p q r, pgS * capV1 t ≤ azR a x y u := by
  intro a ha
  rw [capV1_vpZ ht]
  simp only [vpZ, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl
  · exact (min_le_left _ _).trans (min_le_left _ _)
  · exact (min_le_left _ _).trans (min_le_right _ _)
  · exact min_le_right _ _

theorem le_capV1_vpZ {p q r : ℤ} {x y u t m : ℝ} (ht : t = p * x + q * y + r * u)
    (h : ∀ a ∈ vpZ p q r, m ≤ azR a x y u) : m ≤ pgS * capV1 t := by
  rw [capV1_vpZ ht]
  exact le_min (le_min (h _ (by simp [vpZ])) (h _ (by simp [vpZ]))) (h _ (by simp [vpZ]))

def wA0Z : AZ := (1256785920000, 0, 0, 0)
def wA1Z : AZ := (1204828560000, 0, 0, 0)
def wA2Z : AZ := (2136576000000, 0, -53414400, 0)
def wB0Z : AZ := (1317888000000, 0, -8486400, 0)
def wB1Z : AZ := (1276938000000, 0, -10015200, 0)
def wB2Z : AZ := (1751992320000, 0, 0, 0)
def wAZ : List AZ := [wA0Z, wA1Z, wA2Z]
def wBZ : List AZ := [wB0Z, wB1Z, wB2Z]
def halfXZ : AZ := (1068288000000, 13353600, 0, 0)

theorem halfXZ_eq (x y u : ℝ) : azR halfXZ x y u = pgS * ((1 + x) / 2) := by
  rw [pgS_eq]; simp only [azR, halfXZ, pgM]; push_cast; ring

theorem psi_mul_pos {k A B : ℝ} (hk : 0 < k) : k * psi A B = psi (k * A) (k * B) := by
  unfold psi
  by_cases h : B ≤ A
  · rw [if_pos h, if_pos (mul_le_mul_of_nonneg_left h hk.le)]
  · rw [if_neg h, if_neg (fun h' => h (le_of_mul_le_mul_left h' hk)), mul_zero]

theorem capW_AZ (x y u : ℝ) : pgS * capW x y (9 / 100) =
    psi (min (min (azR wA0Z x y u) (azR wA1Z x y u)) (azR wA2Z x y u)) (azR halfXZ x y u) := by
  unfold capW
  rw [psi_mul_pos (by rw [pgS_eq]; norm_num), halfXZ_eq,
    mul_min_of_nonneg _ _ (by rw [pgS_eq]; norm_num), mul_min_of_nonneg _ _ (by rw [pgS_eq]; norm_num)]
  rw [pgS_eq]
  simp only [azR, wA0Z, wA1Z, wA2Z, pgM]; push_cast
  congr 1; congr 1; congr 1
  all_goals ring

theorem capW_BZ (x y u : ℝ) : pgS * capW x (9 / 100) y =
    psi (min (min (azR wB0Z x y u) (azR wB1Z x y u)) (azR wB2Z x y u)) (azR halfXZ x y u) := by
  unfold capW
  rw [psi_mul_pos (by rw [pgS_eq]; norm_num), halfXZ_eq,
    mul_min_of_nonneg _ _ (by rw [pgS_eq]; norm_num), mul_min_of_nonneg _ _ (by rw [pgS_eq]; norm_num)]
  rw [pgS_eq]
  simp only [azR, wB0Z, wB1Z, wB2Z, pgM]; push_cast
  congr 1; congr 1; congr 1
  all_goals ring

theorem psiTermZ_le {A0 A1 A2 : AZ} {x y u τ : ℝ}
    (e : τ = psi (min (min (azR A0 x y u) (azR A1 x y u)) (azR A2 x y u)) (azR halfXZ x y u)) :
    ∀ a ∈ [A0, A1, A2], τ ≤ pgS / 2 ∨ τ ≤ azR a x y u := by
  intro a ha
  unfold psi at e
  split_ifs at e with h
  · right; rw [e]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
    · exact min_le_right _ _
  · left; rw [e, pgS_eq]; norm_num

theorem psiTermZ_ge {A0 A1 A2 : AZ} {x y u τ : ℝ} {B : ZBox} (hB : B.In x y u)
    (e : τ = psi (min (min (azR A0 x y u) (azR A1 x y u)) (azR A2 x y u)) (azR halfXZ x y u))
    (hact : ∀ a ∈ [A0, A1, A2], 0 ≤ mnbZ (azSub a halfXZ) B) {m : ℝ}
    (hm : ∀ a ∈ [A0, A1, A2], m ≤ mnbZ a B) : m ≤ τ := by
  have hh : ∀ a ∈ [A0, A1, A2], azR halfXZ x y u ≤ azR a x y u := fun a ha => by
    have h1 := mnbZ_le (a := azSub a halfXZ) hB
    rw [azR_sub] at h1
    have h3 : (0 : ℝ) ≤ mnbZ (azSub a halfXZ) B := by exact_mod_cast hact a ha
    linarith
  have hl : ∀ a ∈ [A0, A1, A2], m ≤ azR a x y u := fun a ha => (hm a ha).trans (mnbZ_le hB)
  unfold psi at e
  rw [if_pos (le_min (le_min (hh _ (by simp)) (hh _ (by simp))) (hh _ (by simp)))] at e
  rw [e]
  exact le_min (le_min (hl _ (by simp)) (hl _ (by simp))) (hl _ (by simp))

end Goldbach1745928.V7.Weight
