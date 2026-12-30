module

public import Lift30.Background.Orders.Corona28Recover

/-!
# Complete inverse theorem for a non-torsion circle support

For fixed product support, two candidate stacks suffice. Outside the
first polygon every deletion is free within the size budget. Inside
the first polygon the sole constraint is a finite cyclic square root.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P Q E : Finset ℂ} {h t n : ℕ} {a b g x y z : ℂ}

theorem stack_rotate (z a g : ℂ) (h t : ℕ) :
    (stack a g h t).image (z*·) = stack (z*a) g h t := by
  rw [stack,stack,image_image]
  exact image_congr fun _ _ => (mul_assoc ..).symm

theorem Frame.rotate (f : Frame a g h t) (hz : z∈roots (2*h)) :
    Frame (z*a) g h t := by
  have hu := roots_unit (Nat.mul_pos (by decide : 0<2) f.pos) hz
  exact ⟨by rw [norm_mul,hu,f.anchor,one_mul],f.step,f.infinite,f.pos,f.width⟩

theorem same_layer (hh : 0<h) (ha : a≠0) (hb : b≠0) (he : a^h=b^h) :
    layer h a = layer h b := by
  ext z
  rw [mem_layer hh ha,mem_layer hh hb,he]

theorem same_stack_start (f : Frame a g h t) (hb : ‖b‖=1) (he : a^h=b^h) :
    stack a g h t = stack b g h t := by
  ext z
  rw [mem_stack,mem_stack]
  apply exists_congr
  intro i
  have h₁ := unit_ne (f.coord_unit i)
  have h₂ := mul_ne_zero (unit_ne hb) (pow_ne_zero i (unit_ne f.step))
  rw [same_layer f.pos h₁ h₂ (by rw [mul_pow,mul_pow,he])]

theorem Frame.rotate_square (f : Frame a g h t) (hz : z∈roots (2*h)) :
    stack ((z*a)^2) g h (2*t-1) = stack (a^2) g h (2*t-1) ∧
    layer h ((z*a)^2) = layer h (a^2) := by
  have he : ((z*a)^2)^h=(a^2)^h := by
    rw [←pow_mul,←pow_mul,mul_pow,(mem_roots (Nat.mul_pos (by decide : 0<2) f.pos)).mp hz,one_mul]
  have hu := (f.rotate hz).square
  exact ⟨same_stack_start hu f.square.anchor he,
    same_layer f.pos (unit_ne hu.anchor) (unit_ne f.square.anchor) he⟩

theorem Frame.tip_read (f : Frame a g h t) (hs : P⊆stack a g h t) :
    tip P a h * tip P a h = (P*P) ∩ layer h (a^2) := by
  apply Subset.antisymm
  · exact subset_inter (mul_subset_mul inter_subset_left inter_subset_left) (f.tip_square P)
  intro z hz
  obtain ⟨hz,hl⟩ := mem_inter.mp hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  obtain ⟨hx',hy'⟩ := f.product_first (hs hx) (hs hy) hl
  exact mul_mem_mul (mem_inter.mpr ⟨hx,hx'⟩) (mem_inter.mpr ⟨hy,hy'⟩)

theorem Frame.budget_iff (f : Frame a g h t) (hs : Q⊆stack a g h t) :
    Cut Q a g h t ↔ (2*t-2)*h+(tip Q a h * tip Q a h).card < 2*Q.card := by
  have hc := f.loss_eq hs
  rw [show 2*t-2=2*(t-1) by omega,mul_assoc]
  exact ⟨fun c => by have := c.budget;omega,fun h => ⟨f,hs,by omega⟩⟩

namespace Cut

variable (c : Cut P a g h t)
include c

theorem recover (hu : UnitSet Q) (hm : (Q*Q).card<2*Q.card) (he : P*P=Q*Q) :
    ∃ z∈roots (2*h), Q⊆stack (z*a) g h t := by
  have o := c.common
  have hq : 2≤classes Q := by
    have hx := phase_count o.unit o.small
    have hy := phase_count hu hm
    rw [he] at hx
    have := o.width
    omega
  obtain ⟨k,p⟩ := Corona.common hu hm hq
  obtain rfl := o.same_order p he
  obtain ⟨z,hz,hz'⟩ := o.same_stack p he
  rw [c.fill_eq,stack_rotate] at hz'
  exact ⟨z,hz,(fill_sub o.pos Q).trans hz'.subset⟩

theorem same_product (hz : z∈roots (2*h)) (d : Cut Q (z*a) g h t)
    (he : tip Q (z*a) h * tip Q (z*a) h=tip P a h * tip P a h) :
    P*P=Q*Q := by
  obtain ⟨hs,hl⟩ := c.frame.rotate_square hz
  rw [c.products,d.products,hs,hl,he]

/-- Exact inverse theorem in one normalized chart. -/
theorem inverse (Q : Finset ℂ) :
    (UnitSet Q ∧ (Q*Q).card<2*Q.card ∧ P*P=Q*Q) ↔
      ∃ z∈roots (2*h), Cut Q (z*a) g h t ∧
        tip Q (z*a) h * tip Q (z*a) h=tip P a h * tip P a h := by
  constructor
  · rintro ⟨hu,hm,he⟩
    obtain ⟨z,hz,hs⟩ := c.recover hu hm he
    have f := c.frame.rotate hz
    have he' : tip Q (z*a) h * tip Q (z*a) h=tip P a h * tip P a h := by
      rw [f.tip_read hs,c.frame.tip_read c.sub,he,(c.frame.rotate_square hz).2]
    refine ⟨z,hz,(f.budget_iff hs).mpr ?_,he'⟩
    rwa [he',←c.product_count,he]
  rintro ⟨z,hz,d,he⟩
  exact ⟨d.unit,d.small,c.same_product hz d he⟩

/-- For directions, the five-unit reserve is exactly the one used in diagonal completion. -/
theorem inverse_codes (hd : Deep P a g h t) (Q : Finset ℂ) :
    (UnitSet Q ∧ (codes Q).card+5≤2*Q.card ∧ codes P=codes Q) ↔
      ∃ z∈roots (2*h), Cut Q (z*a) g h t ∧ Deep Q (z*a) g h t ∧
        tip Q (z*a) h * tip Q (z*a) h=tip P a h * tip P a h := by
  have hp := c.deep_iff.mp hd
  have hp' := (unit_frame c.unit (by rw [card_lines];have := codes_le_square c.unit;omega)).1
  constructor
  · rintro ⟨hu,hm,he⟩
    have hq := (unit_frame hu (by rwa [card_lines])).1
    have hc := codes_eq_square hu hm
    have he' : P*P=Q*Q := by
      rw [hp',hq] at he
      simpa [image_image] using congrArg (fun S : Finset ℂ => S.image (-·)) he
    obtain ⟨z,hz,d,he''⟩ := (c.inverse Q).mp ⟨hu,by omega,he'⟩
    exact ⟨z,hz,d,d.deep_iff.mpr (by omega),he''⟩
  rintro ⟨z,hz,d,hq,he⟩
  have hq' := d.deep_iff.mp hq
  have hc := codes_le_square d.unit
  refine ⟨d.unit,by omega,?_⟩
  rw [hp',(unit_frame d.unit (by rw [card_lines];omega)).1,c.same_product hz d he]

end Cut

end Directions.Corona
