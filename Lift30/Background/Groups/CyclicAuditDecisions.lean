module

public import Lift30.Background.Groups.CyclicAuditBits

/-!
# Host exclusions by reduction in the Lean kernel
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Mask

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}

set_option maxHeartbeats 0
set_option maxRecDepth 4096

theorem no_5_10_10 : test 10 5 10=false := by decide +kernel

theorem no_6_14_14 : test 14 6 14=false := by decide +kernel

theorem no_6_14_15 : test 15 6 14=false := by decide +kernel

theorem no_6_15_18 : test 18 6 15=false := by decide +kernel

theorem no_7_18_18 : test 18 7 18=false := by decide +kernel

theorem no_7_19_19 : test 19 7 19=false := by decide +kernel

theorem no_7_20_22 : test 22 7 20=false := by decide +kernel

theorem no_7_20_25 : test 25 7 20=false := by decide +kernel

end Turn.Mask

end Directions
