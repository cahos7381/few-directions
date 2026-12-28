module

public import Directions.Conic.TypeOdd

/-!
# Affine symmetries are preserved under a change of coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


def automorphisms (S : Finset ℂ) := {F : PlaneMap | S.image F=S}

def transport (F L : PlaneMap) : PlaneMap := F.symm.trans (L.trans F)

theorem untransport (F L : PlaneMap) : transport F.symm (transport F L)=L := by
  ext x
  simp [transport]

theorem transported (F : PlaneMap) (h : L∈automorphisms S) :
    transport F L∈automorphisms (S.image F) := by
  change (S.image F).image (transport F L)=S.image F
  change S.image L=S at h
  have hh := congrArg (fun A : Finset ℂ => A.image F) h
  simp only [image_image,Function.comp_def] at hh
  simpa [image_image,Function.comp_def,transport] using hh

theorem transport_count (F : PlaneMap) :
    (automorphisms S).ncard=(automorphisms (S.image F)).ncard := by
  apply Set.ncard_congr (fun L _ => transport F L) (fun _ h => transported F h)
  · intro L G _ _ he
    simpa only [untransport] using congrArg (transport F.symm) he
  intro G hG
  refine ⟨transport F.symm G,?_,by ext x;simp [transport]⟩
  have := transported F.symm hG
  rwa [image_affine_symm] at this

theorem distinct_motion (hz : z≠0) (hw : w≠0) :
    Symmetry.rotation z≠Symmetry.reflection w := by
  intro he
  have h := congrArg (fun G : PlaneMap => G 1) he
  simp [Symmetry.rotation_apply hz,Symmetry.reflection_apply hw] at h
  have hi := congrArg (fun G : PlaneMap => G I) he
  change Symmetry.rotation z I=Symmetry.reflection w I at hi
  rw [Symmetry.rotation_apply hz,Symmetry.reflection_apply hw,h,conj_I] at hi
  have := mul_left_cancel₀ hw hi
  have h' := congrArg Complex.im this
  norm_num at h'

end Turn.Shapes

end Directions
