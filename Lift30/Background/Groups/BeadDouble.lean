module

public import Lift30.Background.Groups.BeadEquivalent

/-!
# Orbit counting by a finite collection of transformations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Neck

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
section
variable {X Y G : Type*} [DecidableEq X] [DecidableEq Y]

theorem orbits (D : Finset X) (I : Finset G) (act : G → X → X) (label : X → Y)
    (maps : ∀ i∈I, ∀ a∈D, act i a∈D)
    (equiv : ∀ a∈D, ∀ b∈D, label a=label b ↔ ∃ i∈I, act i a=b)
    (sizes : ∀ a∈D, ∀ i∈I,
      (I.filter (fun j => act j (act i a)=act i a)).card=
      (I.filter (fun j => act j a=act i a)).card) :
    (D.image label).card*I.card=∑ i∈I, (D.filter fun a => act i a=a).card := by
  let w := fun a => (I.filter (fun j => act j a=a)).card
  have hv : ∑ a∈D, w a=(D.image label).card*I.card := by
    have hs := sum_fiberwise_of_maps_to (g:=label) (t:=D.image label)
      (fun a ha => mem_image_of_mem _ ha) w
    rw [←hs]
    apply sum_const_nat
    intro c hc
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hc
    let B := D.filter fun b => label b=label a
    have hI (i) (hi : i∈I) : act i a∈B :=
      mem_filter.mpr ⟨maps i hi a ha,((equiv a ha _ (maps i hi a ha)).mpr ⟨i,hi,rfl⟩).symm⟩
    calc
      _ = ∑ b∈B, (I.filter fun j => act j a=b).card := by
        refine sum_congr rfl fun b hb => ?_
        obtain ⟨hb,he⟩ := mem_filter.mp hb
        obtain ⟨i,hi,rfl⟩ := (equiv a ha b hb).mp he.symm
        exact sizes a ha i hi
      _ = _ := by
        simpa using sum_fiberwise_of_maps_to (g:=fun i => act i a) hI (fun _ => (1 : ℕ))
  rw [←hv]
  simp only [w,card_filter]
  exact sum_comm

end

end Turn.Neck

end Directions
