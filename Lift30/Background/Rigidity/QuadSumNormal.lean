module

public import Lift30.Background.Rigidity.QuadSumTurn

/-!
# An affine class has one and only one oriented triple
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
def Oriented (N t a b c : ℕ) := Best N t a b c ∧ a+c≤N

theorem Best.reflected (f : Best N t a b c) (hg : IsPrimitiveRoot g N) :
    affineClass (sample g t (rev N t c) (rev N t b) (rev N t a))=affineClass (sample g t a b c) := by
  have hp := f.frame.hp
  have hu : UnitSet (sample g t a b c) := fun _ hx => roots_unit hp ((f.frame.data hg).1 hx)
  rw [←f.reflect hg,shift_reflect hu (pow_ne_zero _ (hg.ne_zero hp.ne')),affineClass_image]

theorem unique (f : Oriented N t a b c) (h : Oriented N t p q r)
    (hg : IsPrimitiveRoot g N) (he : affineClass (sample g t a b c)=affineClass (sample g t p q r)) :
    a=p ∧ b=q ∧ c=r := by
  have hp := f.1.frame.hp
  have hu : UnitSet (sample g t a b c) := fun _ hx => roots_unit hp ((f.1.frame.data hg).1 hx)
  have hv : UnitSet (sample g t p q r) := fun _ hx => roots_unit hp ((h.1.frame.data hg).1 hx)
  have hc := (f.1.frame.data hg).2.2
  have ht := f.1.length
  obtain ⟨x,hx,ha|ha⟩ := (affine_iff hu hv (by omega)).mp he
  · exact (f.1.rigid h.1 hg hx ha).2
  have hn := pow_ne_zero (t-1) (hg.ne_zero hp.ne')
  have hh : shift (x/g^(t-1)) (sample g t (rev N t c) (rev N t b) (rev N t a))=
      sample g t p q r := by
    rw [←f.1.reflect hg,shift_comp,div_mul_cancel₀ _ hn,ha]
  obtain ⟨-,rfl,rfl,rfl⟩ := f.1.other.rigid h.1 hg (div_ne_zero hx hn) hh
  have := f.1.reverse.mp h.2
  have := f.2
  omega

theorem exists_normal (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hs : S∈peak g N t) :
    ∃ a b c, Oriented N t a b c ∧ affineClass (sample g t a b c)=affineClass S := by
  obtain ⟨a,b,c,f,rfl⟩ := (peak_iff ht hp hg).mp hs
  rcases f.ac with h|h
  · exact ⟨a,b,c,⟨f,h⟩,rfl⟩
  exact ⟨_,_,_,⟨f.other,f.reverse.mpr h⟩,f.reflected hg⟩

end Turn.Parts

end Directions
