module

public import Addenda.Asymptotics.SlopeCopySide

/-!
# One correctly oriented pair determines the order on the entire set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Copy

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid
open Real (pi)
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ} {a b d r : ℝ}
    {n m i j k l N : ℕ} {F L : PlaneMap} {ι : Type}
    {f h : ι → ℝ} {p q e : ι → ℂ}


variable {G : ℂ → ℂ} {D : ℝ → ℝ} (o : Drawing P G D)
include o

theorem Drawing.sep (hx : x∈P) (hy : y∈P) (hne : x≠y) :
    (G x).re≠(G y).re :=
  o.new.re_ne (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) (o.ne hx hy hne)

theorem Drawing.swap (hx : x∈P) (hy : y∈P) (hne : x≠y) (h : agrees G x y) :
    agrees G y x := by
  unfold agrees at *
  rw [lt_iff_not_ge,lt_iff_not_ge (a:=(G y).re),(o.old.re_ne hx hy hne).le_iff_lt,
    (o.sep hx hy hne).le_iff_lt,h]

theorem Drawing.all (hx : x∈P) (hy : y∈P) (hne : x≠y) (h : agrees G x y) :
    ∀ u∈P,∀ v∈P,agrees G u v := by
  intro u hu v hv
  by_cases huv : u=v
  · simp [agrees,huv]
  by_cases hxu : x≠u
  · have ha := (o.same_side hx hy hu hne hxu).mp h
    exact (o.same_side hu hx hv hxu.symm huv).mp (o.swap hx hu hxu ha)
  replace hxu := not_not.mp hxu
  subst u
  exact (o.same_side hx hy hv hne huv).mp h

end Turn.Copy

end Directions
