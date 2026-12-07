import Goldbach1745928.V7.Upper.Num.UTree

/-! # Assembling checked `U` subtrees (used by the top module `UCert/UMainCert`)

Kept out of `UTree.lean` so that the shards do not depend on it. -/

namespace Goldbach1745928.V7.Upper.Num

theorem UTree.chk_split_of {R B1 B2 : B3} {i : ℕ} {v : ℚ} {a b : UTree} {p q r : ℤ}
    (h1 : R.loHalf i v = B1) (h2 : R.hiHalf i v = B2) (ha : UTree.chk B1 a = some p)
    (hb : UTree.chk B2 b = some q) (hr : p + q = r) : UTree.chk R (.split i v a b) = some r := by
  subst h1 h2 hr; simp [UTree.chk, ha, hb]

end Goldbach1745928.V7.Upper.Num
