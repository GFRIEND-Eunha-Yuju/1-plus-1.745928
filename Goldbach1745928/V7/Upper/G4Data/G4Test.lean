import Goldbach1745928.V7.Upper.G4Data.G4T0
import Goldbach1745928.V7.Upper.G4Data.G4T1
import Goldbach1745928.V7.Upper.G4Data.G4T2
import Goldbach1745928.V7.Upper.G4Data.G4T3
import Goldbach1745928.V7.Upper.G4Data.G4T4
import Goldbach1745928.V7.Upper.G4Data.G4T5
import Goldbach1745928.V7.Upper.G4Data.G4T6
import Goldbach1745928.V7.Upper.G4Data.G4T7
import Goldbach1745928.V7.Upper.G4Data.G4T8
import Goldbach1745928.V7.Upper.G4Data.G4T9
import Goldbach1745928.V7.Upper.G4Data.G4T10
import Goldbach1745928.V7.Upper.G4Data.G4T11
import Goldbach1745928.V7.Upper.G4Data.G4T12
import Goldbach1745928.V7.Upper.G4Data.G4T13
import Goldbach1745928.V7.Upper.G4Data.G4T14
import Goldbach1745928.V7.Upper.G4Data.G4T15
import Goldbach1745928.V7.Upper.G4Data.G4T16
import Goldbach1745928.V7.Upper.G4Data.G4T17
import Goldbach1745928.V7.Upper.G4Data.G4T18
import Goldbach1745928.V7.Upper.G4Data.G4T19
import Goldbach1745928.V7.Upper.G4Data.G4T20
import Goldbach1745928.V7.Upper.G4Data.G4T21
import Goldbach1745928.V7.Upper.G4Data.G4T22
import Goldbach1745928.V7.Upper.G4Data.G4T23
import Goldbach1745928.V7.Upper.G4Data.G4T24
import Goldbach1745928.V7.Upper.G4Data.G4T25
import Goldbach1745928.V7.Upper.G4Data.G4T26
import Goldbach1745928.V7.Upper.G4Data.G4T27
import Goldbach1745928.V7.Upper.G4Data.G4T28
import Goldbach1745928.V7.Upper.G4Data.G4T29
import Goldbach1745928.V7.Upper.G4Data.G4T30
import Goldbach1745928.V7.Upper.G4Data.G4T31

set_option maxRecDepth 100000

namespace Goldbach1745928.V7.Upper.Num

def G4TestTree : G4Tree := (.split 3 65536000 (.split 1 144179200 (.split 1 131072000 (.split 3 58982400 (.split 1 124518400 G4Data.t0 G4Data.t1) (.split 3 62259200 G4Data.t2 G4Data.t3)) (.split 2 91750400 (.split 3 58982400 G4Data.t4 G4Data.t5) (.split 2 98304000 G4Data.t6 G4Data.t7))) (.split 3 54067200 (.split 1 157286400 (.split 2 85196800 G4Data.t8 G4Data.t9) (.split 2 78643200 G4Data.t10 G4Data.t11)) (.split 0 170393600 (.split 2 81920000 G4Data.t12 G4Data.t13) (.split 3 58982400 G4Data.t14 G4Data.t15)))) (.split 3 78643200 (.split 0 157286400 (.split 0 144179200 (.split 3 72089600 G4Data.t16 G4Data.t17) (.split 0 150732800 G4Data.t18 G4Data.t19)) (.split 1 137625600 (.split 2 95027200 G4Data.t20 G4Data.t21) (.split 2 85196800 G4Data.t22 G4Data.t23))) (.split 3 88473600 (.split 1 127795200 (.split 2 101580800 G4Data.t24 G4Data.t25) (.split 2 95027200 G4Data.t26 G4Data.t27)) (.split 3 95027200 (.split 0 150732800 G4Data.t28 G4Data.t29) (.split 2 104857600 G4Data.t30 G4Data.t31)))))

theorem G4Test_chk : G4Tree.chk ⟨0, 0, 0, 0, 209715200, 209715200, 209715200, 209715200⟩ G4TestTree = some 5034341634824515 := by
  have h : G4Tree.chk ⟨0, 0, 0, 0, 209715200, 209715200, 209715200, 209715200⟩ G4TestTree = some (((((70002451421141 + 89375276184322) + (99742404923334 + 119152210894146)) + ((93328945924206 + 150838452782719) + (234200316306951 + 229933179631896))) + (((110865379117490 + 173372876851166) + (53663284379204 + 87337081274028)) + ((97318671155974 + 264776789584952) + (127569060028959 + 110995515505449)))) + ((((193678235591324 + 184590169599289) + (250461772726695 + 247148171645269)) + ((131708375766294 + 211089426542271) + (84842413101352 + 196983469666528))) + (((125899273514060 + 243515863575108) + (95816664869785 + 240826651969207)) + ((227240497699670 + 130598501591239) + (151250716279643 + 206219534720844))))) := (G4Tree.chk_split_of (B := ⟨0, 0, 0, 0, 209715200, 209715200, 209715200, 209715200⟩) (by decide) (by decide) (G4Tree.chk_split_of (B := ⟨0, 0, 0, 0, 209715200, 209715200, 209715200, 65536000⟩) (by decide) (by decide) (G4Tree.chk_split_of (B := ⟨0, 0, 0, 0, 209715200, 144179200, 209715200, 65536000⟩) (by decide) (by decide) (G4Tree.chk_split_of (B := ⟨0, 0, 0, 0, 209715200, 131072000, 209715200, 65536000⟩) (by decide) (by decide) (G4Tree.chk_split_of (B := ⟨0, 0, 0, 0, 209715200, 131072000, 209715200, 58982400⟩) (by decide) (by decide) G4Data.chk0 G4Data.chk1) (G4Tree.chk_split_of (B := ⟨0, 0, 0, 58982400, 209715200, 131072000, 209715200, 65536000⟩) (by decide) (by decide) G4Data.chk2 G4Data.chk3)) (G4Tree.chk_split_of (B := ⟨0, 131072000, 0, 0, 209715200, 144179200, 209715200, 65536000⟩) (by decide) (by decide) (G4Tree.chk_split_of (B := ⟨0, 131072000, 0, 0, 209715200, 144179200, 91750400, 65536000⟩) (by decide) (by decide) G4Data.chk4 G4Data.chk5) (G4Tree.chk_split_of (B := ⟨0, 131072000, 91750400, 0, 209715200, 144179200, 209715200, 65536000⟩) (by decide) (by decide) G4Data.chk6 G4Data.chk7))) (G4Tree.chk_split_of (B := ⟨0, 144179200, 0, 0, 209715200, 209715200, 209715200, 65536000⟩) (by decide) (by decide) (G4Tree.chk_split_of (B := ⟨0, 144179200, 0, 0, 209715200, 209715200, 209715200, 54067200⟩) (by decide) (by decide) (G4Tree.chk_split_of (B := ⟨0, 144179200, 0, 0, 209715200, 157286400, 209715200, 54067200⟩) (by decide) (by decide) G4Data.chk8 G4Data.chk9) (G4Tree.chk_split_of (B := ⟨0, 157286400, 0, 0, 209715200, 209715200, 209715200, 54067200⟩) (by decide) (by decide) G4Data.chk10 G4Data.chk11)) (G4Tree.chk_split_of (B := ⟨0, 144179200, 0, 54067200, 209715200, 209715200, 209715200, 65536000⟩) (by decide) (by decide) (G4Tree.chk_split_of (B := ⟨0, 144179200, 0, 54067200, 170393600, 209715200, 209715200, 65536000⟩) (by decide) (by decide) G4Data.chk12 G4Data.chk13) (G4Tree.chk_split_of (B := ⟨170393600, 144179200, 0, 54067200, 209715200, 209715200, 209715200, 65536000⟩) (by decide) (by decide) G4Data.chk14 G4Data.chk15)))) (G4Tree.chk_split_of (B := ⟨0, 0, 0, 65536000, 209715200, 209715200, 209715200, 209715200⟩) (by decide) (by decide) (G4Tree.chk_split_of (B := ⟨0, 0, 0, 65536000, 209715200, 209715200, 209715200, 78643200⟩) (by decide) (by decide) (G4Tree.chk_split_of (B := ⟨0, 0, 0, 65536000, 157286400, 209715200, 209715200, 78643200⟩) (by decide) (by decide) (G4Tree.chk_split_of (B := ⟨0, 0, 0, 65536000, 144179200, 209715200, 209715200, 78643200⟩) (by decide) (by decide) G4Data.chk16 G4Data.chk17) (G4Tree.chk_split_of (B := ⟨144179200, 0, 0, 65536000, 157286400, 209715200, 209715200, 78643200⟩) (by decide) (by decide) G4Data.chk18 G4Data.chk19)) (G4Tree.chk_split_of (B := ⟨157286400, 0, 0, 65536000, 209715200, 209715200, 209715200, 78643200⟩) (by decide) (by decide) (G4Tree.chk_split_of (B := ⟨157286400, 0, 0, 65536000, 209715200, 137625600, 209715200, 78643200⟩) (by decide) (by decide) G4Data.chk20 G4Data.chk21) (G4Tree.chk_split_of (B := ⟨157286400, 137625600, 0, 65536000, 209715200, 209715200, 209715200, 78643200⟩) (by decide) (by decide) G4Data.chk22 G4Data.chk23))) (G4Tree.chk_split_of (B := ⟨0, 0, 0, 78643200, 209715200, 209715200, 209715200, 209715200⟩) (by decide) (by decide) (G4Tree.chk_split_of (B := ⟨0, 0, 0, 78643200, 209715200, 209715200, 209715200, 88473600⟩) (by decide) (by decide) (G4Tree.chk_split_of (B := ⟨0, 0, 0, 78643200, 209715200, 127795200, 209715200, 88473600⟩) (by decide) (by decide) G4Data.chk24 G4Data.chk25) (G4Tree.chk_split_of (B := ⟨0, 127795200, 0, 78643200, 209715200, 209715200, 209715200, 88473600⟩) (by decide) (by decide) G4Data.chk26 G4Data.chk27)) (G4Tree.chk_split_of (B := ⟨0, 0, 0, 88473600, 209715200, 209715200, 209715200, 209715200⟩) (by decide) (by decide) (G4Tree.chk_split_of (B := ⟨0, 0, 0, 88473600, 209715200, 209715200, 209715200, 95027200⟩) (by decide) (by decide) G4Data.chk28 G4Data.chk29) (G4Tree.chk_split_of (B := ⟨0, 0, 0, 95027200, 209715200, 209715200, 209715200, 209715200⟩) (by decide) (by decide) G4Data.chk30 G4Data.chk31)))))
  rw [h]; norm_num

end Goldbach1745928.V7.Upper.Num
