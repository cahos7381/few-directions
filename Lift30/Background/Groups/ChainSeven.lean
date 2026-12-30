module

public import Lift30.Background.Groups.ChainPlane

/-!
# The first finite census with two distinct minimal host orders
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Brace

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
open Symmetry
theorem seven_arithmetic :
    braceletCount 10 7=8 ∧ borderCount 6=1 ∧ finiteCount 7 10=9 := by
  decide +kernel

theorem seven : (Moduli.classes 7 10).Finite ∧ (Moduli.classes 7 10).ncard=9 := by
  have hf : (Moduli.classes 7 10).Finite := by
    apply (jamison_four_finite (n:=7) (by decide)).mpr
    refine ⟨by decide,?_⟩
    intro d hd ho hh
    have := Nat.le_of_dvd (by decide : 0<7-1) hh
    rw [Nat.odd_iff] at ho
    interval_cases d
    all_goals first | decide | exact absurd hh (by decide) | exact absurd ho (by decide)
  exact ⟨hf,(count_finite (by decide) hf).trans seven_arithmetic.2.2⟩

end Turn.Brace

end Directions
