module

public import Lift30.Background.Orders.TorsionWheel

/-!
# Uniform intersection of directions from two off-circle points

The order of the roots is unrestricted in the first theorem. The
statement includes finiteness since the natural cardinal alone would
assign zero to an infinite set.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

variable {p q u v : ℂ} {h : ℕ} {A B : Finset ℂ}

theorem direction_fan_intersection (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hp : p ≠ 0) (hp' : ‖p‖ ≠ 1) (hq : q ≠ 0) (hq' : ‖q‖ ≠ 1)
    (hne : p ≠ q) (hop : p ≠ -q) :
    let F := fun (c a : ℂ) => {L : Submodule ℝ ℂ |
      ∃ z : ℂ, (∃ m : ℕ, 0 < m ∧ z^m = 1) ∧
        L = Submodule.span ℝ ({c*z-a} : Set ℂ)}
    (F u p ∩ F v q).Finite ∧ (F u p ∩ F v q).ncard ≤ 56 :=
  Torsion.wheels hu hv hp hp' hq hq' (fun e =>
    hop ((sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_left hne))

theorem direction_fan_finite (hh : 0 < h) (ha : A ⊆ roots h) (hb : B ⊆ roots h)
    (hp : p ≠ 0) (hp' : ‖p‖ ≠ 1) (hq : q ≠ 0) (hq' : ‖q‖ ≠ 1)
    (hne : p^2 ≠ q^2) : (A.image (fan p) ∩ B.image (fan q)).card ≤ 56 := by
  let T := A.image (fan p) ∩ B.image (fan q)
  choose! x hx using fun d (hd : d ∈ T) => mem_image.mp (mem_inter.mp hd).1
  choose! y hy using fun d (hd : d ∈ T) => mem_image.mp (mem_inter.mp hd).2
  have ar := Torsion.Arcs.of_roots (x := x) (y := y) (T := T) hh
    (fun d hd => ha (hx d hd).1) (fun d hd => hb (hy d hd).1)
  refine Torsion.matching hh ar ?_ ?_ hp hp' hq hq' hne (fun d hd =>
    (hx d hd).2.trans (hy d hd).2.symm)
  · intro i hi j hj e
    exact (hx i hi).2.symm.trans ((congrArg (fan p) e).trans (hx j hj).2)
  intro i hi j hj e
  exact (hy i hi).2.symm.trans ((congrArg (fan q) e).trans (hy j hj).2)

end Directions
