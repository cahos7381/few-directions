module

public import Directions.Conic.JamisonLayers

/-!
# Counting singly and doubly occupied antipodal classes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


def both (A : Finset ℂˣ) := A.filter (fun x => -x∈A)

theorem in_both : x∈both A ↔ x∈A ∧ -x∈A := mem_filter

theorem flip (hx : x∈both A) : -x∈both A :=
  in_both.mpr ⟨(in_both.mp hx).2,by rw [neg_neg];exact (in_both.mp hx).1⟩

theorem sq_choice (he : x*x=y*y) : x=y ∨ x= -y := by
  simpa using sign.roots _ _ he

theorem fibre_size (hx : x∈A) :
    (A.filter (fun t => t*t=x*x)).card =
      1 + if x*x∈Signed.diagonal (both A) then 1 else 0 := by
  have hh : x*x∈Signed.diagonal (both A) ↔ -x∈A := by
    refine ⟨?_,fun h => mem_image_of_mem _ (in_both.mpr ⟨hx,h⟩)⟩
    intro h
    obtain ⟨y,hy,he⟩ := mem_image.mp h
    rcases sq_choice he with rfl|h
    · exact (in_both.mp hy).2
    exact h ▸ (in_both.mp hy).1
  simp only [hh]
  split
  · rename_i hv
    have he : A.filter (fun t => t*t=x*x)={x,-x} := by
      ext t
      rw [mem_filter,mem_insert,mem_singleton]
      refine ⟨fun h => sq_choice h.2,?_⟩
      rintro (rfl|rfl)
      · exact ⟨hx,rfl⟩
      exact ⟨hv,neg_mul_neg ..⟩
    rw [he,card_pair (neg_diff x).symm]
  rename_i hv
  have he : A.filter (fun t => t*t=x*x)={x} := by
    ext t
    rw [mem_filter,mem_singleton]
    exact ⟨fun h => (sq_choice h.2).resolve_right (fun he => hv (he ▸ h.1)),
      fun h => h.symm ▸ And.intro hx rfl⟩
  rw [he,card_singleton]

theorem double_count (A : Finset ℂˣ) :
    A.card=(Signed.diagonal A).card+(Signed.diagonal (both A)).card := by
  have ht : Signed.diagonal (both A)⊆Signed.diagonal A := image_mono _ (filter_subset ..)
  have hm : Set.MapsTo (fun z => z*z) (↑A : Set ℂˣ) ↑(Signed.diagonal A) :=
    fun _ hz => mem_image_of_mem _ hz
  rw [card_eq_sum_card_fiberwise hm]
  refine Eq.trans (sum_congr rfl (g:=fun t => 1 + if t∈Signed.diagonal (both A) then 1 else 0) ?_) ?_
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact fibre_size hx
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,sum_boole,filter_mem_eq_inter,
    inter_eq_right.mpr ht]
  simp

theorem both_card (A : Finset ℂˣ) :
    (both A).card=2*(Signed.diagonal (both A)).card := by
  have hh : both (both A)=both A :=
    Subset.antisymm (filter_subset ..) (fun x hx => in_both.mpr ⟨hx,flip hx⟩)
  have := double_count (both A)
  rw [hh] at this;omega

end Turn.Critical

end Directions
