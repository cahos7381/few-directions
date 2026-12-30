module

public import Lift30.Background.Rigidity.QuadSumFlip

/-!
# Each class has two anchored realizations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Parts

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Flank Turn.Three
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}

theorem peak_fiber (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hs : S∈peak g N t) :
    ((peak g N t).filter fun T => affineClass S=affineClass T).card=2 := by
  obtain ⟨a,b,c,hf,rfl⟩ := (peak_iff ht hp hg).mp hs
  let T := sample g t (rev N t c) (rev N t b) (rev N t a)
  have hn : sample g t a b c≠T := by
    unfold T
    rw [←hf.reflect hg]
    exact Ne.symm (hf.asymmetric hg (pow_ne_zero _ (hg.ne_zero hp.ne')))
  refine card_eq_two.mpr ⟨_,_,hn,?_⟩
  ext V
  rw [mem_filter,mem_insert,mem_singleton]
  constructor
  · rintro ⟨hv,he⟩
    obtain ⟨p,q,r,hq,rfl⟩ := (peak_iff ht hp hg).mp hv
    have hu : UnitSet (sample g t a b c) := fun _ hx => roots_unit hp ((hf.frame.data hg).1 hx)
    have hw : UnitSet (sample g t p q r) := fun _ hx => roots_unit hp ((hq.frame.data hg).1 hx)
    have hc := (hf.frame.data hg).2.2
    obtain ⟨x,hx,ha|ha⟩ := (affine_iff hu hw (by omega)).mp he
    · obtain ⟨-,rfl,rfl,rfl⟩ := hf.rigid hq hg hx ha
      exact .inl rfl
    obtain ⟨rfl,rfl,rfl⟩ := hf.mirror hq hg hx ha
    exact .inr rfl
  rintro (rfl|rfl)
  · exact ⟨hs,rfl⟩
  exact ⟨hf.other.peak hg,(hf.reflected hg).symm⟩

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

end Turn.Parts

end Directions
