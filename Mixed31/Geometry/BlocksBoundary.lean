/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.Geometry.BlocksMass

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Label

namespace Blocks

open Fibres Real Label.General
open scoped Pointwise Topology
variable {d k e m M H N J : ℕ}
variable {B U W : Finset (Grid d)} {A : Finset ℂ}
variable {α β ρ y c κ t a b p D X C Y Z : ℝ}

variable (h : Certificate B A e m C ρ)
variable {level : ℝ}


theorem Certificate.transfer (U : Finset (Grid d)) (level : ℝ)
    (S : Finset (Grid d)) (n : Grid d) (i : B) :
    weight (h.inputs U level) (tagOf h.input U m level) S n ≤
    weight (fun _ => h.target) (tagOf h.output U m level) S (n+i.val) := by
  apply weight_translate (h.injective i)
  intro x hx
  obtain ⟨hx,hg⟩ := mem_filter.mp hx
  exact ⟨h.into i (mem_image_of_mem _ hx),hg i⟩

theorem Certificate.boundary (hb : Bounded B H) (hiso : Label.General.Test B c y)
    (N : ℕ) (level : ℝ) :
    let U := box d N
    let D := h.inputs U level
    let F := tagOf h.input U m level
    c*(((d:ℝ)+1)*(∑ n∈U, (((D n).filter fun x => n∈F n x).card:ℝ)) -
      (∑ n∈U, ∑ x∈D n, ((F n x).card:ℝ))/y^d) ≤
    y*d*(((pad d N H).card:ℝ)*h.target.card - ∑ n∈U, ((D n).card:ℝ)) := by
  intro U D F
  rw [←nsmul_eq_mul,←sum_const]
  refine collect (G:=tagOf h.output U m level) (E:=fun _ => h.target)
    (fun _ _ _ _ => tag_subset ..) (fun _ _ _ _ => tag_subset ..) ?_
  intro S
  apply hiso
  · intro n _
    unfold weight
    positivity
  · intro n _
    unfold weight
    positivity
  intro n hn b hb'
  exact ⟨pad_move hb hn hb',h.transfer U level S n ⟨b,hb'⟩⟩



end Blocks

end Label

end ComplexGap

end Directions.Critical
