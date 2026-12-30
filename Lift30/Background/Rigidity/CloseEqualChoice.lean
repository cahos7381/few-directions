module

public import Lift30.Background.Rigidity.CloseEqualEndpoints

/-!
# The projection consists exactly of one of the two open semicircles
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rim

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v α β δ : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J d : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

variable {U B C : Finset ℂ}
open Turn.Margin

open Turn.Neck Turn.Run


def Consecutive (S : Finset ℂ) (r d : ℕ) :=
  choices S d=front r d ∨ choices S d=(front r d)⁻¹

theorem Pair.open_arc (f : Pair S r d δ) (hw : IsPrimitiveRoot w (2*r))
    (he : shadow S d=shift c (arc w (r+1))) :
    choices S d=forward w r ∨ choices S d=(forward w r)⁻¹ := by
  have hc := f.orient_arc hw he
  have hn : c≠0 := by rcases hc with rfl|rfl <;> norm_num
  have hs : c^2=1 := sq_eq_one_iff.mpr hc
  have hq := open_choice hw f.width
  have hh : shift c (forward w r)=choices S d := by
    apply eq_of_subset_of_card_le _ (by rw [shift_size hn,f.slice.size,hq.size])
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_shift.mp hx
    have hu := (sides_mem.mp (hq.sub hy)).2
    refine choices_mem.mpr ⟨mem_image.mp ?_,by rwa [mul_pow,hs,one_mul]⟩
    change c*y∈shadow S d
    rw [he]
    obtain ⟨i,hi,rfl⟩ := (forward_mem hw).mp hy
    exact mem_shift.mpr ⟨_,mem_arc.mpr ⟨i,by have := mem_Ico.mp hi;omega,rfl⟩,rfl⟩
  rcases hc with rfl|rfl
  · exact .inl (by rw [←hh,shift_one])
  exact .inr (by rw [←hh,turned];exact neg_eq_iff_eq_neg.mpr (forward_flip hw).symm)

theorem Pair.small_arc (f : Pair S 2 d δ) : Consecutive S 2 d := by
  have hs := front_slice (r:=2) (by decide) f.pos
  obtain ⟨x,hx⟩ := card_eq_one.mp hs.size
  have hv : x∈sides 2 := hs.sub (by rw [hx];simp)
  unfold Consecutive
  rcases f.slice.pick _ hv with h|h
  · exact .inl (eq_of_subset_of_card_le (t:=choices S d) (s:=front 2 d)
      (by rw [hx];exact singleton_subset_iff.mpr h)
      (by rw [hs.size,f.slice.size])).symm
  exact .inr (eq_of_subset_of_card_le (t:=choices S d) (s:=(front 2 d)⁻¹)
    (by rw [hx,inv_singleton];exact singleton_subset_iff.mpr h)
    (by rw [card_inv,hs.size,f.slice.size])).symm

theorem Pair.consecutive (f : Pair S r d δ) (hr : 1<r)
    (hg : Hop g (2*r*d)) (hu : (breaks S g).card<2*d) : Consecutive S r d := by
  by_cases ha : r=2
  · subst r;exact f.small_arc
  obtain ⟨c,hc⟩ := f.single hg (by omega) hu
  have hw := primitive_step (base_prim f.hp) f.width f.pos
  rcases f.oriented hg hc with rfl|rfl
  · have hi := f.open_arc hw.inv hc
    rw [forward_reciprocal,inv_inv] at hi
    exact hi.symm
  rw [inv_pow,inv_inv] at hc
  exact f.open_arc hw hc

end Turn.Rim

end Directions
