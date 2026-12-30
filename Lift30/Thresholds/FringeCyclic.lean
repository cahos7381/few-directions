/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FringeSquare

/-!
# A finite cyclic implementation of the endpoint test
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Three

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase


def circleIndex (x w : ℂ) (i : Fin h) : ℂ := x*w^i.val

def offDiagonal (S : Finset (Fin h)) :=
  ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1+p.2)

theorem circle_injective (hx : x≠0) (hw : IsPrimitiveRoot w h) :
    Function.Injective (circleIndex (h:=h) x w) := by
  intro i j he
  exact Fin.ext (hw.pow_inj i.isLt j.isLt (mul_left_cancel₀ hx he))

theorem circle_mul (hw : IsPrimitiveRoot w h) (i j : Fin h) :
    circleIndex x w i * circleIndex x w j = circleIndex (x^2) w (i+j) := by
  simp only [circleIndex,Fin.val_add]
  rw [mul_mul_mul_comm,←pow_add,pow_two]
  have hp : w^(i.val+j.val)=w^((i.val+j.val)%h) := by
    conv_lhs => rw [←Nat.mod_add_div (i.val+j.val) h]
    rw [pow_add,pow_mul,hw.pow_eq_one,one_pow,mul_one]
  rw [hp]

theorem circle_all (hh : 0<h) (ha : a≠0) (hx : x∈Directions.layer h a)
    (hw : IsPrimitiveRoot w h) :
    (univ : Finset (Fin h)).image (circleIndex x w) = Directions.layer h a := by
  have hx' := (mem_layer hh ha).mp hx
  have hn : x≠0 := by
    intro he
    rw [he,zero_pow hh.ne'] at hx'
    exact pow_ne_zero _ ha hx'.symm
  refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
  · intro i _
    rw [mem_layer hh ha,circleIndex,mul_pow,pow_right_comm,hw.pow_eq_one,one_pow,mul_one,hx']
  rw [card_image_of_injective _ (circle_injective hn hw),card_layer hh ha,
    card_univ,Fintype.card_fin]

theorem circle_card (hh : 0<h) (ha : ‖a‖=1) (hx : x∈Directions.layer h a)
    (hw : IsPrimitiveRoot w h) (S : Finset (Fin h)) :
    (products (S.image (circleIndex x w))).card=(offDiagonal S).card := by
  have hx' := unit_ne (layer_unit hh ha hx)
  have hi := circle_injective hx' hw
  have hu : UnitSet (S.image (circleIndex x w)) := by
    intro p hp
    apply layer_unit hh ha
    rw [←circle_all hh (unit_ne ha) hx hw]
    exact image_mono _ (subset_univ S) hp
  have he : products (S.image (circleIndex x w))=(offDiagonal S).image (circleIndex (x^2) w) := by
    ext z
    rw [mem_products hu,offDiagonal,image_image,mem_image]
    constructor
    · rintro ⟨p,hp,q,hq,hne,rfl⟩
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
      exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,
        fun h => hne (congrArg _ h)⟩,(circle_mul hw i j).symm⟩
    rintro ⟨⟨i,j⟩,hij,rfl⟩
    obtain ⟨hij,hne⟩ := mem_filter.mp hij
    obtain ⟨hi',hj⟩ := mem_product.mp hij
    exact ⟨_,mem_image_of_mem _ hi',_,mem_image_of_mem _ hj,hi.ne hne,circle_mul hw i j⟩
  rw [he,card_image_of_injective _ (circle_injective (pow_ne_zero _ hx') hw)]

end Directions.BandGap.Lift.Drop.Gram.Three
