module

public import Addenda.Configurations.Bands28Compare

/-!
# The full fibre, including all deletions and the optional centre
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

def centred (T : Finset ℂ) (h n : ℕ) :=
  ((catalogue T).filter fun X => CentralTest X h).biUnion fun X =>
    ((Phase.lift h X).powersetCard (n-1)).image (fun S => affineClass (insert 0 S))

theorem centred_sub (ht : UnitSet T) (ho : Odd T.card)
    (hh : 0<h) (hw : T.card*h+7≤2*n) : ↑(centred T h n) ⊆ fibre T h n := by
  intro C hC
  obtain ⟨X,hx,hC⟩ := mem_biUnion.mp hC
  obtain ⟨hx,hc⟩ := mem_filter.mp hx
  obtain ⟨P,hp,rfl⟩ := mem_image.mp hC
  obtain ⟨hp,he⟩ := mem_powersetCard.mp hp
  have s := (in_catalogue ht ho).mp hx
  have hd : Packed P X h := by
    have hsize := card_le_card hp
    rw [card_lift hh s.unit] at hsize
    have hv := congrArg (·*h) s.width
    rw [mul_assoc,Nat.add_mul,one_mul] at hv
    exact ⟨s.unit,hp,by rw [card_lift hh s.unit];omega⟩
  obtain ⟨hg,hf⟩ := hd.insert_centre hc
  have hz : 0∉P := fun h => unit_ne (hd.norm _ h) rfl
  exact ⟨_,hg,by rw [card_insert_of_notMem hz,he];omega,by
    rw [hf,←s.labels];exact hd.codes_eq,rfl⟩

/-- A full finite list of the actual affine classes. -/
theorem fibre_list (ht : UnitSet T) (hr : RigidChoice T) (ho : Odd T.card)
    (hh : 0<h) (hn : large n T.card) (hw : T.card*h+7≤2*n) :
    fibre T h n=↑(circular T h n ∪ centred T h n) := by
  rw [coe_union]
  refine Set.Subset.antisymm ?_ (Set.union_subset (circular_sub ht ho hh hw)
    (centred_sub ht ho hh hw))
  rintro _ ⟨P,hg,hP,hm,rfl⟩
  obtain ⟨F,X,s,r⟩ := inverse hg hh ht hr hm (by rwa [hP]) (by rwa [hP])
  have hx := (in_catalogue ht ho).mpr s
  have hc : (P.image F).card=n := by rw [card_image_of_injective _ F.injective,hP]
  by_cases hz : 0∈P.image F
  · have h := r.central_test hg (by have := s.width;omega) hz
    refine .inr (mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨hx,h⟩,mem_image.mpr
      ⟨(P.image F).erase 0,mem_powersetCard.mpr ⟨r.sample.inside,?_⟩,?_⟩⟩)
    · rw [card_erase_of_mem hz,hc]
    rw [insert_erase hz,affineClass_image]
  have hs := r.sample.inside
  rw [erase_eq_of_notMem hz] at hs
  exact .inl (mem_image.mpr ⟨P.image F,mem_biUnion.mpr
    ⟨X,hx,mem_powersetCard.mpr ⟨hs,hc⟩⟩,affineClass_image ..⟩)

theorem fibre_finite (ht : UnitSet T) (hr : RigidChoice T)
    (hh : 0<h) (hn : large n T.card) (hw : T.card*h+7≤2*n) :
    (fibre T h n).Finite := by
  by_cases ho : Odd T.card
  · rw [fibre_list ht hr ho hh hn hw];exact Finset.finite_toSet _
  have hz : fibre T h n=∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨P,hg,hc,hs,-⟩
    exact ho (((realization hh ht hr hn hw).mp ⟨P,hg,hc,hs⟩).1)
  rw [hz];exact Set.finite_empty

theorem fibre_turn (hh : 0<h) (ha : ‖a‖=1) : fibre T h n ⊆ fibre (shift a T) h n := by
  obtain ⟨c,hc⟩ := root_exists hh (unit_ne ha)
  have hu : ‖c‖=1 := (pow_left_inj₀ (norm_nonneg c) zero_le_one hh.ne').mp
    (by rw [←norm_pow,hc,ha,one_pow])
  obtain ⟨z,hz,he⟩ := square_root hu
  let L := multiplyBy z (unit_ne hz)
  rintro _ ⟨P,hg,hp,hs,rfl⟩
  refine ⟨_,hg.image_affine L,by rw [card_image_of_injective _ L.injective,hp],?_,affineClass_image ..⟩
  have hl : codes (P.image L)=shift c (codes P) := by
    rw [codes_affine,codes,shift,image_image]
    refine image_congr fun x _ => ?_
    change code (z*x.1-z*x.2)=c*code (x.1-x.2)
    rw [←mul_sub,code_mul,code_unit hz,he]
  rw [hl,hs,Palette,Palette,←hc,←lift_scale hh (unit_ne hu),shift,shift,image_image,image_image]
  exact image_congr fun _ _ => mul_neg ..

theorem fibre_rotate (hh : 0<h) (ha : ‖a‖=1) :
    fibre (shift a T) h n=fibre T h n := by
  apply Set.Subset.antisymm _ (fibre_turn hh ha)
  have he := fibre_turn (T:=shift a T) (n:=n) hh (show ‖a⁻¹‖=1 by rw [norm_inv,ha,inv_one])
  rwa [shift_comp,inv_mul_cancel₀ (unit_ne ha),shift_one] at he

end Bands
end Directions
