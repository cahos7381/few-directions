module

public import Lift30.Background.Groups.BeadActions

/-!
# A complete equivalence test after normalizing the missing labels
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
def Same (U V : Finset ℂ) := U=V ∨ -U=V ∨ U⁻¹=V ∨ -U⁻¹=V

theorem pair_equiv (f : Pair S r d δ) (h : Pair T r d δ) (hc : 5≤S.card) :
    affineClass S=affineClass T ↔ Same (choices S d) (choices T d) := by
  constructor
  · intro he
    rcases same_ratio f h hc he with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · rcases sq_eq_one_iff.mp hx with rfl|rfl
      · exact .inl (by rw [shift_one])
      exact .inr (.inl (by rw [turned,choices_neg _ f.odd]))
    have hv : x^2=(half δ d)^2 := hx.trans (half_sq f.odd f.step).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with rfl|rfl
    · exact .inr (.inr (.inl (by rw [choices_half f.step,choices_inv])))
    exact .inr (.inr (.inr (by rw [shift_neg,choices_neg _ f.odd,choices_half f.step,choices_inv])))
  have hq : half δ d≠0 := pow_ne_zero _ (f.step.ne_zero f.pos.ne')
  rw [affine_iff f.border.unit h.border.unit hc]
  rintro (he|he|he|he)
  · exact ⟨1,one_ne_zero,.inl (by rw [shift_one];exact f.unique h he)⟩
  · have h' : Pair (-S) r d δ := opposite_choice f
    refine ⟨-1,neg_ne_zero.mpr one_ne_zero,.inl ?_⟩
    rw [turned]
    apply h'.unique h
    rwa [choices_neg _ f.odd]
  · refine ⟨_,hq,.inr ((mirror_pair f).unique h ?_)⟩
    rwa [choices_half f.step,choices_inv]
  refine ⟨_,neg_ne_zero.mpr hq,.inr ?_⟩
  rw [shift_neg]
  have h' : Pair (-(shift (half δ d) S⁻¹)) r d δ := opposite_choice (mirror_pair f)
  apply h'.unique h
  rwa [choices_neg _ f.odd,choices_half f.step,choices_inv]

theorem make_choices (s : Slice U r) (hd : 1<d) (ho : Odd d) (hg : IsPrimitiveRoot δ d) :
    choices (make r d δ U) d=U := choices_assemble s (by omega) (unstep (by omega) ho hg)

theorem make_equiv (s : Slice U r) (t : Slice V r) (hd : 1<d) (ho : Odd d)
    (hg : IsPrimitiveRoot δ d) (hc : 4≤r*d) :
    affineClass (make r d δ U)=affineClass (make r d δ V) ↔ Same U V := by
  have f := make_pair s hd ho hg
  rw [pair_equiv f (make_pair t hd ho hg) (by rw [f.size_exact];omega),
    make_choices s hd ho hg,make_choices t hd ho hg]

end Turn.Neck

end Directions
