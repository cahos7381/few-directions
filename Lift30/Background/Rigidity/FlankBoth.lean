module

public import Lift30.Background.Rigidity.FlankRepresent

/-!
# Exactly two anchored sets per affine class
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Flank

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
theorem peak_fiber (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hs : S∈peak g N t) :
    ((peak g N t).filter fun T => affineClass S=affineClass T).card=2 := by
  obtain ⟨b,c,hf,rfl⟩ := (model ht hp hg).mp hs
  let T := vertices g t (rev N t c) (rev N t b)
  have hn : vertices g t b c≠T := by
    unfold T
    rw [←hf.reflect ht hg]
    exact Ne.symm (hf.asymmetric ht hg (pow_ne_zero _ (hg.ne_zero hp.ne')))
  refine card_eq_two.mpr ⟨_,_,hn,?_⟩
  ext V
  rw [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hv,he⟩
    obtain ⟨p,q,hq,rfl⟩ := (model ht hp hg).mp hv
    rcases (hf.equivalence hq ht hg).mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl rfl
    exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨hs,rfl⟩
  exact ⟨peak_iff.mpr (layout_valid ht (hf.other ht) hg),(hf.reflected_class ht hg).symm⟩

theorem peak_size (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    (peak g N t).card=2*classCount N t := by
  let D := peak g N t
  have h (C) (hc : C∈D.image affineClass) : (D.filter fun S => affineClass S=C).card=2 := by
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hc
    simpa only [eq_comm] using peak_fiber ht hp hg hs
  have he := sum_fiberwise_of_maps_to (g:=affineClass) (t:=D.image affineClass)
    (fun _ hs => mem_image_of_mem _ hs) (s:=D) (fun _ => (1 : ℕ))
  simp only [sum_const,smul_eq_mul,mul_one] at he
  rw [sum_const_nat h] at he
  rw [←peak_shapes ht hp hg,mul_comm]
  exact he.symm

end Turn.Flank

end Directions
