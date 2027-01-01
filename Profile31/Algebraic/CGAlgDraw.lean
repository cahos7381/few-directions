/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Algebraic.CGAlgBoxes

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Choice of a generic offset and exact separation of all layers. -/

namespace ComplexGap

namespace Algebraic

namespace Block

variable {S : Finset Chart} {n : ℕ} (H : Block S n)

def draw (t u x : ℂ) := u*(t+x)/H.D

def copy (t : ℂ) := (H.U ×ˢ H.B).image fun p => H.draw t p.1 p.2

theorem mem {t u x : ℂ} (hu : u∈H.U) (hx : x∈H.B) :
    H.draw t u x ∈ H.copy t :=
  mem_image.mpr ⟨(u,x),mem_product.mpr ⟨hu,hx⟩,rfl⟩

theorem draw_act {z : Chart} {u : ℂ} (t x : ℂ) (hv : z.1*u∈H.U) :
    act z (H.draw t u x) = H.draw t (z.1*u) (x+H.D*z.2/(z.1*u)) := by
  have hd := H.dn
  have hn := H.un (z.1*u) hv
  unfold act draw
  rw [←add_assoc,mul_add (z.1*u),mul_div_cancel₀ _ hn]
  field_simp

theorem fresh (Z : Finset ℂ) : ∃ t, Disjoint (H.copy t) Z ∧ (H.copy t).card = H.size := by
  let Y := H.U ×ˢ H.B
  let I := (Y ×ˢ Y).image fun p =>
    (p.2.1*p.2.2-p.1.1*p.1.2)/(p.1.1-p.2.1)
  let J := (Y ×ˢ Z).image fun p => p.2*H.D/p.1.1-p.1.2
  obtain ⟨t,ht⟩ := _root_.Infinite.exists_notMem_finset (I ∪ J)
  refine ⟨t,disjoint_left.mpr ?_,?_⟩
  · intro w hw hz
    obtain ⟨⟨u,x⟩,hp,h⟩ := mem_image.mp hw
    have hu := H.un u (mem_product.mp hp).1
    apply ht
    refine mem_union_right _ (mem_image.mpr ⟨((u,x),w),mem_product.mpr ⟨hp,hz⟩,?_⟩)
    change u*(t+x)/H.D=w at h
    change w*H.D/u-x=t
    rw [←(div_eq_iff H.dn).mp h,mul_div_cancel_left₀ _ hu,add_sub_cancel_right]
  unfold copy size
  rw [←card_product,card_image_iff]
  rintro ⟨u,x⟩ hp ⟨v,y⟩ hq h
  have hu := H.un u (mem_product.mp hp).1
  change u*(t+x)/H.D = v*(t+y)/H.D at h
  rw [div_left_inj₀ H.dn] at h
  by_cases e : u=v
  · subst v
    rw [mul_right_inj' hu,add_left_cancel_iff] at h
    exact Prod.ext rfl h
  exfalso
  apply ht
  refine mem_union_left _ (mem_image.mpr ⟨((u,x),(v,y)),mem_product.mpr ⟨hp,hq⟩,?_⟩)
  change (v*y-u*x)/(u-v)=t
  rw [div_eq_iff (sub_ne_zero.mpr e)]
  linear_combination -h

end Block

end Algebraic

end ComplexGap

end Directions.Critical
