/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

theorem sign_multiplier {a : ℝ} (ha : a ≠ 0) :
    ∃ k : ℤ, k*k = 1 ∧ ∀ b : ℝ, signReal b = k * signReal (a*b) := by
  rcases ha.lt_or_gt with h|h
  · refine ⟨-1,by norm_num,?_⟩
    intro b
    rcases lt_trichotomy b 0 with hb|hb|hb
    · rw [signReal_neg.mpr hb,signReal_pos.mpr (mul_pos_of_neg_of_neg h hb),mul_one]
    · rw [hb,mul_zero,signReal_zero.mpr rfl,mul_zero]
    rw [signReal_pos.mpr hb,signReal_neg.mpr (mul_neg_of_neg_of_pos h hb)]
    norm_num
  refine ⟨1,one_mul _,?_⟩
  intro b
  rw [one_mul]
  rcases lt_trichotomy b 0 with hb|hb|hb
  · rw [signReal_neg.mpr hb,signReal_neg.mpr (mul_neg_of_pos_of_neg h hb)]
  · rw [hb,mul_zero]
  rw [signReal_pos.mpr hb,signReal_pos.mpr (mul_pos h hb)]

end OrderTypes

theorem sameOrder_image (P : Finset ℂ) (F : PlaneMap) : SameOrder P (P.image F) := by
  let f : P → P.image F := fun x => ⟨F x,mem_image_of_mem F x.property⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => Subtype.ext (F.injective (congrArg Subtype.val h))
    rintro ⟨z,hz⟩
    obtain ⟨x,hx,he⟩ := mem_image.mp hz
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let G : PlaneMap := F.linear.toAffineEquiv
  have hz : G 0 = 0 := map_zero F.linear
  have hd (x y : ℂ) : F x - F y = G (x-y) := by
    change F x - F y = F.linear (x-y)
    rw [affine_linear F x,affine_linear F y,map_sub,add_sub_add_right_eq_sub]
  obtain ⟨k,hk,h⟩ := OrderTypes.sign_multiplier (Atlas.Moment.multiplier_ne hz)
  refine ⟨Equiv.ofBijective f hf,k,hk,?_⟩
  intro a b c
  change Atlas.signReal (turn ↑a ↑b ↑c) = k * Atlas.signReal (turn (F a) (F b) (F c))
  rw [turn,turn,hd,hd,Atlas.Moment.affine_det hz]
  exact h _

theorem orderType_image (P : Finset ℂ) (F : PlaneMap) : orderType (P.image F) = orderType P :=
  orderType_eq.mpr (sameOrder_image P F).symm

theorem Sporadic.same_order {P Q : Finset ℂ} (hp : Sporadic P) (hq : Sporadic Q) :
    SameOrder P Q ↔ OrderTypes.score P = OrderTypes.score Q := by
  obtain ⟨X,hX,F,rfl⟩ := hp
  obtain ⟨Y,hY,G,rfl⟩ := hq
  refine ⟨OrderTypes.invariant,fun e => ?_⟩
  have a := sameOrder_image P F
  have b := sameOrder_image Q G
  apply a.trans
  refine SameOrder.trans ((sporadics_same_order hX hY).mpr ?_) b.symm
  rw [←OrderTypes.invariant a,←OrderTypes.invariant b,e]

end Directions.Critical
