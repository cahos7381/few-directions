module

public import Lift30.Background.Rigidity.FlankSlots

/-!
# Representatives of top families and the exact affine count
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
def row (g : ℂ) (t : ℕ) (s : Slot) :=
  vertices g t (2*t-2+s.1) (3*t-2+s.1+s.2)

def classCount (N t : ℕ) := if 5*t-4≤N then (N-(5*t-4)+2)^2/4 else 0

theorem front_card (ht : 3≤t) (hg : IsPrimitiveRoot g N) :
    (front g N t).card=classCount N t := by
  rw [classCount]
  split
  · rename_i hh
    rw [←amount_floor,←slots_card]
    symm
    refine card_bij (fun s _ => row g t s) ?_ ?_ ?_
    · rintro ⟨i,j⟩ hs
      rw [slot_mem] at hs
      exact (front_mem ht hg).mpr ⟨2*t-2+i,3*t-2+i+j,by unfold Direct;omega,rfl⟩
    · rintro ⟨i,j⟩ hs ⟨p,q⟩ hs' he
      rw [slot_mem] at hs hs'
      have h₁ : Direct N t (2*t-2+i) (3*t-2+i+j) := by unfold Direct;omega
      have h₂ : Direct N t (2*t-2+p) (3*t-2+p+q) := by unfold Direct;omega
      obtain ⟨ha,hb⟩ := h₁.unique h₂ ht hg (congrArg affineClass he)
      rw [show i=p by omega,show j=q by omega]
    intro S hs
    obtain ⟨b,c,hf,rfl⟩ := (front_mem ht hg).mp hs
    unfold Direct at hf
    refine ⟨⟨b-(2*t-2),c-(b+t)⟩,slot_mem.mpr (by omega),?_⟩
    simp only [row]
    rw [show 2*t-2+(b-(2*t-2))=b by omega,show 3*t-2+(b-(2*t-2))+(c-(b+t))=c by omega]
  rename_i hh
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  intro S hs
  obtain ⟨b,c,hf,-⟩ := (front_mem ht hg).mp hs
  exact hh ((hf.layout ht).lower ht)

theorem all_represented (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    (peak g N t).image affineClass=(front g N t).image affineClass := by
  refine Subset.antisymm ?_ (image_mono _ (filter_subset ..))
  intro C h
  obtain ⟨S,hs,rfl⟩ := mem_image.mp h
  obtain ⟨b,c,hf,rfl⟩ := (model ht hp hg).mp hs
  rcases hf.either ht with hd|hd
  · exact mem_image_of_mem _ ((front_mem ht hg).mpr ⟨_,_,hd,rfl⟩)
  exact mem_image.mpr ⟨_,(front_mem ht hg).mpr ⟨_,_,hd,rfl⟩,hf.reflected_class ht hg⟩

theorem peak_shapes (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    ((peak g N t).image affineClass).card=classCount N t := by
  rw [all_represented ht hp hg,←front_card ht hg]
  apply card_image_of_injOn
  intro S hs T ht' he
  obtain ⟨b,c,hf,rfl⟩ := (front_mem ht hg).mp hs
  obtain ⟨p,q,hq,rfl⟩ := (front_mem ht hg).mp ht'
  obtain ⟨rfl,rfl⟩ := hf.unique hq ht hg he
  rfl

end Turn.Flank

end Directions
