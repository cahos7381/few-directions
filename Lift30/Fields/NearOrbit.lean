/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.NearMotion
/-!
# The extra affine invariant of a punctured stack
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {p c b : ℂ} {k j l : ℕ}

open Turn Turn.Petals Turn.Wheel Turn.Neck Turn.Shapes
open scoped ComplexConjugate

variable {i : ℕ}

open Turn.Rim Turn.Margin

theorem erased_transfer (h : Stack g t q) (h' : Stack w t q)
    (hs : g^t=w^t ∨ g^t=(w^t)⁻¹) (hi : i<q) (hx : x^t=(g^t)^i) :
    ∃ z : ℂ, z^t=(w^t)^i ∧
      affineClass ((layers g t q).erase x)=affineClass ((layers w t q).erase z) := by
  rcases hs with hs|hs
  · exact ⟨x,by rw [hx,hs],by rw [layers_congr h.pos h.nonzero h'.nonzero hs]⟩
  have hf := (layer_index h.pos h.nonzero).mpr ⟨i,hi,hx⟩
  let F := Symmetry.reflection 1
  have he : (layers g t q).image F=layers w t q := by
    rw [show F=Symmetry.reflection 1 from rfl,←shift_reflect h.model.unit one_ne_zero,
      shift_one,h.flip]
    apply layers_congr h.pos h.inverse.nonzero h'.nonzero
    rw [inv_pow,hs,inv_inv]
  refine ⟨F x,?_,affineClass_eq_iff.mpr ⟨F,by rw [image_erase F.injective,he]⟩⟩
  unfold F
  rw [Symmetry.reflection_apply one_ne_zero,one_mul,←Complex.inv_eq_conj (h.model.unit _ hf),
    inv_pow,hx,hs,inv_pow,inv_inv]

theorem erased_class_iff (h : Stack g t q) (h' : Stack w t q) (he : Even t)
    (hi : i<q) (hj : j<q) (hx : x^t=(g^t)^i) (hy : y^t=(w^t)^j) :
    affineClass ((layers g t q).erase x)=affineClass ((layers w t q).erase y) ↔
      (g^t=w^t ∨ g^t=(w^t)⁻¹) ∧ (i=j ∨ i+j+1=q) := by
  have hx' := (layer_index h.pos h.nonzero).mpr ⟨_,hi,hx⟩
  have hy' := (layer_index h'.pos h'.nonzero).mpr ⟨_,hj,hy⟩
  constructor
  · intro ha
    obtain ⟨F,hF,_⟩ := ((stack_paired h he).erase_iff (stack_paired h' he)
      hx' hy' (stack_general h') (stack_card_six h')).mp ha
    have hs := (h.equiv h').mp (affineClass_eq_iff.mpr ⟨F,hF⟩)
    obtain ⟨z,hz,hz'⟩ := erased_transfer h h' hs hi hx
    exact ⟨hs,(stack_erased h' he hi hj hz hy).mp (hz'.symm.trans ha)⟩
  rintro ⟨hs,hij⟩
  obtain ⟨z,hz,hz'⟩ := erased_transfer h h' hs hi hx
  exact hz'.trans ((stack_erased h' he hi hj hz hy).mpr hij)

def deletionClasses (P : Finset ℂ) : Finset (Set (Finset ℂ)) :=
  P.image fun x => affineClass (P.erase x)

theorem deletionClasses_affine (F : PlaneMap) (P : Finset ℂ) :
    deletionClasses (P.image F)=deletionClasses P := by
  unfold deletionClasses
  rw [image_image]
  refine image_congr ?_
  intro x _
  rw [Function.comp_apply,←image_erase F.injective,affineClass_image]

def markedClass (g : ℂ) (t q i : ℕ) := affineClass ((layers g t q).erase (g^i))

theorem layer_power (g : ℂ) (t i : ℕ) : (g^i)^t=(g^t)^i := by
  rw [←pow_mul,mul_comm,pow_mul]

theorem marked_iff (h : Stack g t q) (h' : Stack w t q) (he : Even t)
    (hi : i<(q+1)/2) (hj : j<(q+1)/2) :
    markedClass g t q i=markedClass w t q j ↔
      (g^t=w^t ∨ g^t=(w^t)⁻¹) ∧ i=j := by
  have := h.width
  rw [markedClass,markedClass,erased_class_iff h h' he (by omega : i<q)
    (by omega : j<q) (layer_power ..) (layer_power ..)]
  apply and_congr_right
  intro _
  omega

theorem stack_classes (h : Stack g t q) (he : Even t) :
    deletionClasses (layers g t q)=(range ((q+1)/2)).image (markedClass g t q) := by
  ext C
  simp only [deletionClasses,mem_image,mem_range]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi,he'⟩ := (layer_index h.pos h.nonzero).mp hx
    let j := min i (q-1-i)
    refine ⟨j,by unfold j;omega,?_⟩
    exact (stack_erased h he (by unfold j;omega : j<q) hi
      (layer_power g t j) he').mpr (by unfold j;omega)
  rintro ⟨i,hi,rfl⟩
  exact ⟨g^i,(layer_index h.pos h.nonzero).mpr ⟨i,by omega,layer_power ..⟩,rfl⟩

theorem stack_class_count (h : Stack g t q) (he : Even t) :
    (deletionClasses (layers g t q)).card=(q+1)/2 := by
  rw [stack_classes h he,card_image_of_injOn,card_range]
  exact fun _ hi _ hj hh => ((marked_iff h h he (mem_range.mp hi) (mem_range.mp hj)).mp hh).2

theorem Peak.deletions (h : Peak P K q t F) (hp : Over K P) (hq : 2≤q) :
    ∃ g, UnitStep K t g ∧ deletionClasses P =
      (range ((q+1)/2)).image (markedClass g t q) ∧
        (deletionClasses P).card=(q+1)/2 := by
  obtain ⟨T,g,hg,hT⟩ := h.chain hp
  have hs := hg.stack h.largest hq
  rw [hT,Drop.chain,deletionClasses_affine]
  exact ⟨g,hg,stack_classes hs h.largest.even,stack_class_count hs h.largest.even⟩

end Directions.BandGap.Lift.Drop
