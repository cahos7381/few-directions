module

public import Addenda.Configurations.Bands28CentralForm
public import Lift30.Background.Groups.BeadOrbit

/-!
# From phase solutions to actual affine classes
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

/-- All classes attainable with this precise set of directions and this many points. -/
def fibre (T : Finset ℂ) (h n : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ P, General P ∧ P.card=n ∧ codes P=Palette h T ∧ affineClass P=C}

/-- Full layers and no centre. -/
def label (h : ℕ) (X : Finset ℂ) := affineClass (Phase.lift h X)

def models (T : Finset ℂ) (h : ℕ) := (catalogue T).image (label h)

theorem models_sub (ht : UnitSet T) (hh : 3≤h) (hk : 2*k=T.card+1) :
    ↑(models T h) ⊆ fibre T h (k*h) := by
  intro C hc
  obtain ⟨X,hx,rfl⟩ := mem_image.mp hc
  have s := (in_catalogue ht (by exact ⟨k-1,by omega⟩)).mp hx
  have he : X.card=k := by have := s.width;omega
  have hp : 0<h := by omega
  refine ⟨_,(s.unit.lifted hp).general,by rw [card_lift hp s.unit,he],?_,rfl⟩
  rw [chords_lift hh s.unit,s.labels]
  rfl

theorem fibre_eq (ht : UnitSet T) (hr : RigidChoice T) (hh : 7≤h)
    (hk : 2*k=T.card+1) (hk' : 2≤k) (hn : large (k*h) T.card)
    (hf : ¬(Even k ∧ Odd h ∧ Punctured T k)) :
    fibre T h (k*h)=↑(models T h) := by
  refine Set.Subset.antisymm ?_ (models_sub ht (by omega) hk)
  rintro C ⟨P,hg,hP,hm,rfl⟩
  have he : T.card=2*k-1 := by omega
  have hl : T.card*h+7≤2*P.card := by rw [he,hP];exact full_budget hh hk' le_rfl
  obtain ⟨F,X,s,r⟩ := inverse hg (by omega) ht hr hm (by rwa [hP]) hl
  have hx : X.card=k := by have := s.width;omega
  have hz : 0∉P.image F := by
    intro hz
    have hv := s.central hr (r.central_test hg (by omega) hz)
    rw [hx] at hv
    exact hf hv
  have hw := r.full (by rw [hx];exact hP) hz
  exact mem_image.mpr ⟨X,(in_catalogue ht s.odd).mpr s,by
    rw [label,←hw,affineClass_image]⟩

theorem lift_scale (hh : 0<h) (hc : c≠0) (X : Finset ℂ) :
    shift c (Phase.lift h X)=Phase.lift h (shift (c^h) X) := by
  ext z
  rw [mem_shift,mem_lift hh,mem_shift]
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,(mem_lift hh).mp hu,(mul_pow ..).symm⟩
  rintro ⟨v,hv,he⟩
  exact ⟨c⁻¹*z,by rw [mem_lift hh,mul_pow,inv_pow,←he,
    inv_mul_cancel_left₀ (pow_ne_zero _ hc)];exact hv,mul_inv_cancel_left₀ hc _⟩

theorem lift_reverse (hh : 0<h) (X : Finset ℂ) :
    (Phase.lift h X)⁻¹=Phase.lift h X⁻¹ := by
  ext z
  rw [mem_inv',mem_lift hh,mem_lift hh,mem_inv',inv_pow]

theorem label_eq (hh : 0<h) (hu : UnitSet X) (hv : UnitSet Y)
    (hn : 5≤X.card*h) :
    label h X=label h Y ↔ ∃ a : ℂ, a≠0 ∧ (shift a X=Y ∨ shift a X⁻¹=Y) := by
  rw [label,label,Turn.Neck.affine_iff (hu.lifted hh) (hv.lifted hh)
    (by rw [card_lift hh hu];exact hn)]
  have hu' : UnitSet X⁻¹ := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := mem_inv.mp hz
    rw [norm_inv,hu _ hw,inv_one]
  constructor
  · rintro ⟨c,hc,hc'⟩
    have hw : ‖c‖=1 := by
      obtain ⟨x,hx⟩ := card_pos.mp (show 0<(Phase.lift h X).card by rw [card_lift hh hu];omega)
      rcases hc' with hc'|hc'
      · have he := hv.lifted hh _ (hc'.subset (mem_shift.mpr ⟨_,hx,rfl⟩))
        rwa [norm_mul,hu.lifted hh _ hx,mul_one] at he
      have he := hv.lifted hh _ (hc'.subset (mem_shift.mpr ⟨_,inv_mem_inv hx,rfl⟩))
      rwa [norm_mul,norm_inv,hu.lifted hh _ hx,inv_one,mul_one] at he
    have hp : ‖c^h‖=1 := by rw [norm_pow,hw,one_pow]
    rw [lift_reverse hh,lift_scale hh hc,lift_scale hh hc] at hc'
    exact ⟨c^h,pow_ne_zero _ hc,hc'.imp
      (lift_injective hh (unit_shift hp hu) hv)
      (lift_injective hh (unit_shift hp hu') hv)⟩
  rintro ⟨a,ha,he⟩
  obtain ⟨c,rfl⟩ := root_exists hh ha
  have hc : c≠0 := by intro h; rw [h,zero_pow hh.ne'] at ha;exact ha rfl
  refine ⟨c,hc,?_⟩
  rw [lift_reverse hh,lift_scale hh hc,lift_scale hh hc]
  exact he.imp (congrArg (Phase.lift h)) (congrArg (Phase.lift h))

theorem label_shift (hh : 0<h) (ha : a≠0) : label h (shift a X)=label h X := by
  obtain ⟨c,rfl⟩ := root_exists hh ha
  have hc : c≠0 := by intro h; rw [h,zero_pow hh.ne'] at ha;exact ha rfl
  rw [label,label,←lift_scale hh hc,shift_rotate hc,affineClass_image]

theorem models_shift (hh : 0<h) (ht : UnitSet T) (ho : Odd T.card) (ha : ‖a‖=1) :
    models (shift a T) h=models T h := by
  have hu := unit_shift ha ht
  have hv : Odd (shift a T).card := by rwa [shift_size (unit_ne ha)]
  obtain ⟨b,hb,rfl⟩ := square_root ha
  have hn := unit_ne hb
  have hi : ‖b⁻¹‖=1 := by rw [norm_inv,hb,inv_one]
  ext C
  rw [models,models,mem_image,mem_image]
  constructor
  · rintro ⟨S,hs,rfl⟩
    have hc := ((in_catalogue hu hv).mp hs).scale hi
    rw [shift_comp,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hn),shift_one] at hc
    exact ⟨_,(in_catalogue ht ho).mpr hc,label_shift hh (inv_ne_zero hn)⟩
  rintro ⟨S,hs,rfl⟩
  exact ⟨_,(in_catalogue hu hv).mpr (((in_catalogue ht ho).mp hs).scale hb),label_shift hh hn⟩

end Bands
end Directions
