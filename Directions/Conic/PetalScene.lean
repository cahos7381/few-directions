module

public import Directions.Conic.PetalDepth

/-!
# Applying the run and depth arguments to an adjacent pair on an ellipse
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


structure Scene (P : Finset ℂ) (F : PlaneMap) (A H X : Finset ℂˣ)
    (s t : ℂˣ) (i : ℕ) : Prop extends Frame P F A H X where
  sweep : Crosses (A*A) s (t/s)
  losses : (defect A s).card+(defect A t).card≤vacancies P i
  step : ‖(↑(t/s) : ℂ)‖=1

theorem Frame.scene (f : Frame P F A H X) (hp : Regular P) (hi : i+1<(lines P).card) :
    ∃ s t, Scene P F A H X s t i := by
  obtain ⟨a,ha⟩ := at_exists hp (i:=i) (by omega)
  obtain ⟨b,hb⟩ := at_exists hp hi
  have hu := f.sizeP
  have hh := defect_le hp ha f.eq.symm.subset f.unit
  have hl := defect_le hp hb f.eq.symm.subset f.unit
  refine ⟨label F a,label F b,f,?_,?_,?_⟩
  · rw [f.all]
    exact crosses hp f.eq.symm.subset f.unit ha hb
  · unfold vacancies;omega
  rw [Units.val_div_eq_div_val,norm_div,label_val,label_val,norm_neg,norm_neg]
  exact (congrArg₂ (· / ·) (code_norm (vec_ne F b)) (code_norm (vec_ne F a))).trans (div_one _)

namespace Scene
variable (c : Scene P F A H X s t i)
include c

theorem length : P.card≤(phases H.card A).card * vacancies P i := by
  rw [c.sizeP]
  exact (c.length_bound c.sweep c.proper).trans (Nat.mul_le_mul_left _ c.losses)

theorem excess_le :
    2*P.card+(X.card-A.card)≤(lines P).card+vacancies P i := by
  rw [c.sizeP,c.sizeB]
  have := c.excess c.sweep c.proper
  have := c.losses
  omega

theorem first_bound :
    (starts X (t/s)).card≤vacancies P i+(X.card-A.card) :=
  (starts_mono c.contain).trans (Nat.add_le_add_right ((starts_bound A s t).trans c.losses) _)

end Scene

end Turn.Petals

end Directions
