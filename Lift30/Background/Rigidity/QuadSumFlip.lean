module

public import Lift30.Background.Rigidity.QuadSumTotal

/-!
# Reflection never fixes an extremal configuration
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

theorem Best.mirror (f : Best N t a b c) (h : Best N t p q r) (hg : IsPrimitiveRoot g N)
    (hx : x≠0) (he : shift x (sample g t a b c)⁻¹=sample g t p q r) :
    rev N t c=p ∧ rev N t b=q ∧ rev N t a=r := by
  have hn := pow_ne_zero (t-1) (hg.ne_zero f.frame.hp.ne')
  apply And.right (f.other.rigid h hg (div_ne_zero hx hn) ?_)
  rw [←f.reflect hg,shift_comp,div_mul_cancel₀ _ hn,he]

theorem Best.asymmetric (f : Best N t a b c) (hg : IsPrimitiveRoot g N) (hx : x≠0) :
    shift x (sample g t a b c)⁻¹≠sample g t a b c := by
  intro he
  have h := f.mirror f hg hx he
  have ht := f.length
  have ha := f.ac
  have := f.spacing
  unfold Second at ha
  unfold rev at h
  omega

theorem no_symmetry (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hs : S∈peak g N t) (he : S.image F=S) : F=AffineEquiv.refl ℝ ℂ := by
  obtain ⟨hb,-,hc,-⟩ := peak_mem.mp hs
  have h := Brace.member hp hb (by omega) (F:=F) (by rwa [he])
  have hu : UnitSet S := fun _ hx => roots_unit hp (hb hx)
  obtain ⟨a,b,c,hf,rfl⟩ := (peak_iff ht hp hg).mp hs
  rcases Brace.group_mem.mp h with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · have hn := unit_ne (roots_unit hp hx)
    rw [←shift_rotate hn] at he
    rw [(hf.rigid hf hg hn he).1,Symmetry.rotation_one]
  have hn := unit_ne (roots_unit hp hx)
  rw [←shift_reflect hu hn] at he
  exact (hf.asymmetric hg hn he).elim

end Turn.Parts

end Directions
