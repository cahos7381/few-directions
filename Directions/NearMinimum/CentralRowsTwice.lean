module

public import Directions.NearMinimum.CentralRowsShift

/-!
# Two successive shifts would produce a forbidden antipode
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Chart
variable (c : Chart X G)
include c

theorem impossible {b v w w' : ℂ} (hz : z ∈ X) (hw : w ∈ X) (hw' : w' ∈ X)
    (hz' : c.point (-z)*c.point z=c.point b*c.point y)
    (hu : c.point z*c.point u=c.point b*c.point v)
    (hv : c.point z*c.point v=c.point b*c.point w)
    (hy : c.point u*c.point y=c.point b*c.point w') : False := by
  apply c.gap hw hw'
  apply mul_right_cancel (b:=c.point z*c.point b)
  calc
    c.point (-w)*(c.point z*c.point b) = c.point (-z)*(c.point b*c.point w) := by
      rw [←mul_assoc,c.cross hw hz];ac_rfl
    _ = c.point y*(c.point b*c.point v) := by
      rw [←hv,←mul_assoc,hz'];ac_rfl
    _ = c.point z*(c.point u*c.point y) := by rw [←hu];ac_rfl
    _ = c.point w'*(c.point z*c.point b) := by rw [hy];ac_rfl

theorem twice {b : ℂ} (hz : z ∈ X) (hz' : c.point (-z)*c.point z=c.point b*c.point y)
    (hs : A ⊆ X)
    (hv : ∀ u ∈ A, ∃ w ∈ X, c.point u*c.point y=c.point b*c.point w) :
    A.card ≤ 2*(lost c b z).card := by
  let U := lost c b z
  let f := fun p : ℂ => c.point z*c.point p
  let g := fun p : ℂ => c.point b*c.point p
  have ht : A.image f ⊆ U.image f ∪ U.image g := by
    intro d hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    by_cases h : u ∈ U
    · exact mem_union_left _ (mem_image_of_mem _ h)
    have h₀ : ∃ v ∈ X, c.point z*c.point u=c.point b*c.point v := by
      by_contra he
      exact h (mem_filter.mpr ⟨hs hu,he⟩)
    obtain ⟨v,hv',he⟩ := h₀
    refine mem_union_right _ (mem_image.mpr ⟨v,mem_filter.mpr ⟨hv',?_⟩,he.symm⟩)
    rintro ⟨w,hw,hq⟩
    obtain ⟨w',hw',hy⟩ := hv u hu
    exact c.impossible hz hw hw' hz' he hq hy
  have hf : Set.InjOn f ↑A := fun _ hx _ hy h =>
    c.inj (in_joint (hs hx)) (in_joint (hs hy)) (mul_left_cancel h)
  rw [←card_image_of_injOn hf,two_mul]
  exact (card_le_card ht).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))

end Chart

end CompleteViews

end Directions
