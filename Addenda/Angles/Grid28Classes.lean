module

public import Addenda.Angles.Grid28Axis

/-!
# Recovering the completed lift from a dense sample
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


namespace LatticeGrid

variable {A V U B : Finset ℂ} {q j : ℕ}

open Critical

variable {Z : Set (Finset ℂ)}

theorem nonreflected_count (hu : UnitSet X) (hr : RigidChoice X) (hs : ¬Reflected X)
    (hh : 0<h) (hn : 5≤n) (hw : (2*X.card-1)*h<2*n) :
    (sampleClasses X h n).card=turns (X.card*h) h n := by
  rw [←count_spins hh hu n,sampleClasses]
  apply card_image_eq_of_fibers
  intro P hp Q hq
  have h₁ : UnitSet P := fun _ hx => hu.lifted hh _ ((mem_powersetCard.mp hp).1 hx)
  have h₂ : UnitSet Q := fun _ hx => hu.lifted hh _ ((mem_powersetCard.mp hq).1 hx)
  have h₃ := lift_projection hu hh hw hp
  have h₄ := lift_projection hu hh hw hq
  rw [spin_eq hh]
  refine ⟨?_,?_⟩
  · intro he
    obtain ⟨a,ha,hz|hz⟩ := (Turn.Neck.affine_iff h₁ h₂
      (by rwa [(mem_powersetCard.mp hp).2])).mp he
    · have ht := congrArg (Critical.proj h) hz
      rw [proj_shift,h₃,h₄] at ht
      exact ⟨_,(mem_roots hh).mpr (hr _ (fun _ hx => ht.subset (mem_shift.mpr ⟨_,hx,rfl⟩))),hz⟩
    rw [←flip_eq] at hz
    have ht := congrArg (Critical.proj h) hz
    rw [projected_flip,h₃,h₄] at ht
    exact (hs ⟨_,pow_ne_zero _ ha,ht⟩).elim
  rintro ⟨a,ha,rfl⟩
  rw [shift_rotate (unit_ne (roots_unit hh ha)),affineClass_image]

theorem sample_inverse (hh : 0<h) (hu : UnitSet X) :
    sampleClasses X⁻¹ h n=sampleClasses X h n := by
  have hv : UnitSet X⁻¹ := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_inv.mp hx
    rw [norm_inv,hu _ hy,inv_one]
  have ht {S : Finset ℂ} (hs : UnitSet S) :
      sampleClasses S h n ⊆ sampleClasses S⁻¹ h n := by
    intro Z hz
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hz
    have hP := mem_powersetCard.mp hp
    have hu' : UnitSet P := fun _ hx => hs.lifted hh _ (hP.1 hx)
    refine mem_image.mpr ⟨P⁻¹,mem_powersetCard.mpr ⟨?_,by rw [card_inv,hP.2]⟩,?_⟩
    · rw [←lift_reverse hh]
      intro x hx
      rw [Finset.mem_inv'] at hx ⊢
      exact hP.1 hx
    rw [←shift_one P⁻¹,Turn.Neck.shift_reflect hu' one_ne_zero,affineClass_image]
  exact Subset.antisymm (by simpa using ht hv) (ht hu)

theorem samples_follow (hu : UnitSet X) (hv : UnitSet Y) (hh : 0<h) (hk : 5≤X.card*h)
    (he : label h X=label h Y) : sampleClasses X h n=sampleClasses Y h n := by
  obtain ⟨a,ha,rfl|rfl⟩ := (label_eq hh hu hv hk).mp he
  · exact (sampleClasses_rotate hh ha).symm
  rw [sampleClasses_rotate hh ha,sample_inverse hh hu]

theorem overlap (hu : UnitSet X) (hv : UnitSet Y) (hh : 0<h) (hn : 5≤n)
    (hk : 5≤X.card*h) (hw : (2*X.card-1)*h<2*n) (hw' : (2*Y.card-1)*h<2*n)
    (hx : Z∈sampleClasses X h n) (hy : Z∈sampleClasses Y h n) : label h X=label h Y := by
  obtain ⟨P,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨Q,hq,he⟩ := mem_image.mp hy
  have h₁ : UnitSet P := fun _ hx => hu.lifted hh _ ((mem_powersetCard.mp hp).1 hx)
  have h₂ : UnitSet Q := fun _ hx => hv.lifted hh _ ((mem_powersetCard.mp hq).1 hx)
  have h₃ := lift_projection hu hh hw hp
  have h₄ := lift_projection hv hh hw' hq
  apply (label_eq hh hu hv hk).mpr
  obtain ⟨a,ha,hz|hz⟩ := (Turn.Neck.affine_iff h₁ h₂
    (by rwa [(mem_powersetCard.mp hp).2])).mp he.symm
  · have ht := congrArg (Critical.proj h) hz
    rw [proj_shift,h₃,h₄] at ht
    exact ⟨_,pow_ne_zero _ ha,.inl ht⟩
  rw [←flip_eq] at hz
  have ht := congrArg (Critical.proj h) hz
  rw [projected_flip,h₃,h₄,flip_eq] at ht
  exact ⟨_,pow_ne_zero _ ha,.inr ht⟩

end LatticeGrid

end Bands
end Directions
