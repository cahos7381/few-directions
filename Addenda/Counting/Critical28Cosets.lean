module

public import Addenda.Configurations.Bands28Set
public import Lift30.Background.Orders.Corona28Class
public import Directions.Occupancy.Scherk
public import Directions.Occupancy.Progression

/-!
# An elementary critical square decomposition in the circle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

def proj (h : ℕ) (A : Finset ℂ) := A.image (·^h)
def slice (h : ℕ) (A : Finset ℂ) (b : ℂ) := A.filter (fun x => x^h=b)

theorem in_proj : b∈proj h A ↔ ∃ x∈A, x^h=b := mem_image

theorem in_slice : x∈slice h A b ↔ x∈A ∧ x^h=b := mem_filter

theorem slice_sub : slice h A b⊆A := filter_subset ..

theorem in_fibre (hb : b∈proj h A) : (slice h A b).Nonempty := by
  obtain ⟨x,hx,he⟩ := in_proj.mp hb
  exact ⟨_,in_slice.mpr ⟨hx,he⟩⟩

theorem proj_sq (h : ℕ) (A : Finset ℂ) : proj h (A*A)=proj h A*proj h A :=
  image_mul (powMonoidHom h : ℂ →* ℂ) (s:=A) (t:=A)

theorem one_proj (A : Finset ℂ) : proj 1 A=A := by simp [proj]

theorem proj_comp (h q : ℕ) (A : Finset ℂ) : proj (h*q) A=proj q (proj h A) := by
  simp only [proj,image_image,Function.comp_def,pow_mul]

theorem slice_unit (hu : UnitSet A) (h : ℕ) (b : ℂ) : UnitSet (slice h A b) :=
  fun _ hx => hu _ (in_slice.mp hx).1

theorem slice_orbit (h : ℕ) (A : Finset ℂ) (b : ℂ) : InOrbit (slice h A b) h :=
  fun _ hx _ hy => (in_slice.mp hx).2.trans (in_slice.mp hy).2.symm

theorem full_slice (hh : 0<h) (hb : b∈proj h A) (hc : c∈proj h A)
    (hu : UnitSet A) (hs : h<(slice h A b).card+(slice h A c).card) :
    Phase.lift h {b*c}⊆A*A := by
  obtain ⟨x,hx⟩ := in_fibre hb
  obtain ⟨y,hy⟩ := in_fibre hc
  have he := (slice_orbit h A b).full (slice_orbit h A c) (slice_unit hu _ _)
    (slice_unit hu _ _) hh hx hy hs
  rw [mul_pow,(in_slice.mp hx).2,(in_slice.mp hy).2] at he
  rw [←he]
  exact fun _ hz => by
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp hz
    exact mul_mem_mul (slice_sub hv) (slice_sub hw)

theorem split_sub (hh : 0<h) (A : Finset ℂ) (b : ℂ) :
    A ⊆ Phase.lift h ((proj h A).erase b) ∪ slice h A b := by
  intro x hx
  by_cases hx' : x^h=b
  · exact mem_union_right _ (in_slice.mpr ⟨hx,hx'⟩)
  exact mem_union_left _ ((mem_lift hh).mpr (mem_erase.mpr ⟨hx',in_proj.mpr ⟨_,hx,rfl⟩⟩))

theorem two_parts (hh : 0<h) (hb : b∈proj h A) (hc : c∈proj h A) (hd : b≠c)
    (hu : UnitSet A) (hl : (proj h A).card*h<A.card+h) :
    h<(slice h A b).card+(slice h A c).card := by
  have ht := mem_erase.mpr ⟨hd.symm,hc⟩
  have hm : A ⊆ Phase.lift h (((proj h A).erase b).erase c) ∪
      (slice h A b ∪ slice h A c) := by
    intro x hx
    by_cases h₁ : x^h=b
    · exact mem_union_right _ (mem_union_left _ (in_slice.mpr ⟨hx,h₁⟩))
    by_cases h₂ : x^h=c
    · exact mem_union_right _ (mem_union_right _ (in_slice.mpr ⟨hx,h₂⟩))
    exact mem_union_left _ ((mem_lift hh).mpr (mem_erase.mpr
      ⟨h₂,mem_erase.mpr ⟨h₁,in_proj.mpr ⟨_,hx,rfl⟩⟩⟩))
  have he := (card_le_card hm).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have hs : UnitSet (((proj h A).erase b).erase c) :=
    fun _ hx => power_unit hu h _ (mem_erase.mp (mem_erase.mp hx).2).2
  rw [card_lift hh hs,card_erase_of_mem ht,card_erase_of_mem hb] at he
  have h₁ := card_pos.mpr (show ((proj h A).erase b).Nonempty from ⟨c,ht⟩)
  rw [card_erase_of_mem hb] at h₁
  rw [show (proj h A).card=((proj h A).card-1-1)+2 by omega,add_mul,two_mul] at hl
  omega

end Critical

end Bands
end Directions
