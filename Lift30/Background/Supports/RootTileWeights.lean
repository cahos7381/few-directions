module

public import Lift30.Background.Supports.RootTileQuotient

/-!
# Explicit weighted coordinate kernels yield tilings
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover
open Multiplicative
variable {r : ℕ}
variable {W : Type*} [AddCommGroup W] [DecidableEq W]
def weight (w : Fin r → W) : Grid r →+ W where
  toFun v := ∑ i, v i • w i
  map_zero' := by simp
  map_add' v u := by simp [add_smul,sum_add_distrib]

def lattice (w : Fin r → W) : AddSubgroup (Grid r) := evenGrid r ⊓ (weight w).ker

def values (w : Fin r → W) : Finset (Multiplicative W) :=
  (univ : Finset (Label r)).image fun u => ofAdd (if u.2 then w u.1 else -(w u.1))

omit [DecidableEq W] in
theorem apply_weight (w : Fin r → W) (i : Fin r) (b : Bool) :
    weight w (unitVec i b)=if b then w i else -(w i) := by
  change (∑ j, (unitVec i b j) • w j)=_
  rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => by
    rw [unitVec,Pi.single_eq_of_ne hj,zero_smul]),unitVec,Pi.single_eq_same]
  cases b <;> simp [sign]

theorem values_eq (w : Fin r → W) :
    (tips r).image (AddMonoidHom.toMultiplicative (weight w))=values w := by
  rw [tips,image_image]
  refine image_congr (fun t _ => ?_)
  exact congrArg ofAdd (apply_weight w t.1 t.2)

theorem weights_cover [Fintype W] (hn : 0<r) (w : Fin r → W)
    (hw : Fintype.card W=1+2*r*(r-1))
    (hv : (restricted (values w)).card=Fintype.card W) :
    (tile r).image (weight w)=univ ∧ Set.InjOn (weight w) (↑(tile r)) := by
  have hs := mapped_subset (tips r) (AddMonoidHom.toMultiplicative (weight w))
  rw [values_eq] at hs
  have ht : (tile r).image (weight w)=
      ((restricted (tips r)).image (AddMonoidHom.toMultiplicative (weight w))).image toAdd := by
    rw [tile,image_image,image_image]
    rfl
  have hu : ((tile r).image (weight w)).card=Fintype.card W := by
    apply le_antisymm (card_le_univ ..)
    rw [ht,card_image_of_injective _ toAdd.injective,←hv]
    exact card_le_card hs
  exact ⟨eq_univ_of_card _ hu,card_image_iff.mp (by rw [hu,hw,tile_size hn])⟩

theorem builds [Fintype W] (hn : 0<r) (w : Fin r → W) (hw : Fintype.card W=1+2*r*(r-1))
    (hv : (restricted (values w)).card=Fintype.card W) : Tiling (lattice w) := by
  obtain ⟨h₁,h₂⟩ := weights_cover hn w hw hv
  refine ⟨inf_le_left,?_⟩
  intro v ha
  obtain ⟨b,hb,he⟩ := mem_image.mp (h₁.symm.subset (mem_univ (weight w v)))
  refine ⟨b,⟨hb,(evenGrid r).sub_mem ha (tile_sub hn hb),?_⟩,?_⟩
  · change weight w (v-b)=0
    rw [map_sub,he,sub_self]
  rintro y ⟨hy,-,hm⟩
  change weight w (v-y)=0 at hm
  rw [map_sub,sub_eq_zero] at hm
  exact h₂ hy hb (hm.symm.trans he.symm)

end Shell

end Directions
