module

public import Addenda.Counting.Corona28Front

/-!
# Uniqueness up to a finite rotation and deletion

If the endpoint product itself is one complete regular b-gon, every
other small-doubling realization of the same product lies in a rotation
by a 2b-th root of unity of the largest realization. This applies in
particular at the first defective threshold.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P Q E : Finset ℂ} {h b t n : ℕ} {a g x y z : ℂ}

theorem double_root_sub (hb : 0<b) (hh : 0<h) (hd : b∣h) :
    roots (2*b) ⊆ roots (2*h) := by
  intro z hz
  rw [mem_roots (Nat.mul_pos (by decide : 0<2) hh)]
  obtain ⟨j,rfl⟩ := hd
  rw [←mul_assoc,pow_mul,(mem_roots (Nat.mul_pos (by decide : 0<2) hb)).mp hz,one_pow]

theorem root_tip (hb : 0<b) (ha : ‖a‖=1) (hs : E*E = layer b (a^2)) (hy : y∈E) :
    y/a∈roots (2*b) ∧ E⊆layer b y := by
  have ha' := unit_ne ha
  have he : ∀ x∈E, x^b*y^b=(a^2)^b := by
    intro x hx
    rw [←mul_pow]
    exact (mem_layer hb (pow_ne_zero _ ha')).mp (hs ▸ mul_mem_mul hx hy)
  have hy' : y≠0 := by
    intro hz
    have h := he y hy
    rw [hz,zero_pow hb.ne',zero_mul] at h
    exact (pow_ne_zero _ (pow_ne_zero _ ha')) h.symm
  constructor
  · rw [mem_roots (Nat.mul_pos (by decide : 0<2) hb),div_pow,pow_mul,pow_mul,pow_two y,
      mul_pow,he y hy,div_self (pow_ne_zero _ (pow_ne_zero _ ha'))]
  intro x hx
  exact (mem_layer hb hy').mpr (mul_right_cancel₀ (pow_ne_zero _ hy') ((he x hx).trans (he y hy).symm))

namespace Frame

variable (f : Frame a g h t)
include f

theorem front_recover (hb : 0<b) (hd : b∣h) (hu : UnitSet Q)
    (hm : (Q*Q).card<2*Q.card) (he : front a g h t b * front a g h t b=Q*Q) :
    ∃ z∈roots (2*b), Q⊆(front a g h t b).image (z*·) := by
  have c := f.front_cut hb hd
  obtain ⟨u,hu',d,he'⟩ := (c.inverse Q).mp ⟨hu,hm,he⟩
  rw [f.front_tip hb hd,layer_square hb f.anchor (E:=layer b a) Subset.rfl
    (by rw [card_layer hb (unit_ne f.anchor)];omega)] at he'
  obtain ⟨y,hy⟩ := card_pos.mp d.tip_pos
  obtain ⟨hz,hE⟩ := root_tip hb f.anchor he' hy
  have hv : y∈layer h (u*a) := (mem_inter.mp hy).2
  have hv' := d.unit _ (mem_inter.mp hy).1
  have hp := (mem_layer f.pos (unit_ne d.frame.anchor)).mp hv
  refine ⟨y/a,hz,?_⟩
  rw [rotate_front (unit_ne (roots_unit (Nat.mul_pos (by decide : 0<2) hb) hz)),
    div_mul_cancel₀ _ (unit_ne f.anchor),front,←same_stack_start d.frame hv' hp.symm,
    same_layer f.pos (unit_ne hv') (unit_ne d.frame.anchor) hp]
  intro x hx
  by_cases hn : x∈layer h (u*a)
  · exact mem_union.mpr (.inr (hE (mem_inter.mpr ⟨hx,hn⟩)))
  exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨d.sub hx,hn⟩))

theorem front_inverse (hb : 0<b) (hd : b∣h) (Q : Finset ℂ) :
    (UnitSet Q ∧ (Q*Q).card<2*Q.card ∧ front a g h t b * front a g h t b=Q*Q) ↔
    ((2*t-2)*h+b < 2*Q.card ∧ ∃ z∈roots (2*b), Q⊆(front a g h t b).image (z*·)) := by
  constructor
  · rintro ⟨hu,hm,he⟩
    exact ⟨by rw [←f.front_count hb hd,he];exact hm,f.front_recover hb hd hu hm he⟩
  rintro ⟨hm,z,hz,hs⟩
  have hz' := double_root_sub hb f.pos hd hz
  have d := f.rotate hz'
  rw [rotate_front (unit_ne (roots_unit (Nat.mul_pos (by decide : 0<2) hb) hz))] at hs
  obtain ⟨c,he⟩ := d.front_dense hb hd hs hm
  obtain ⟨hs',hl⟩ := f.rotate_square hz'
  have hp : ((z*a)^2)^b=(a^2)^b := by
    rw [←pow_mul,←pow_mul,mul_pow,(mem_roots (Nat.mul_pos (by decide : 0<2) hb)).mp hz,one_mul]
  refine ⟨c.unit,c.small,?_⟩
  rw [f.front_products hb hd,c.products,he,hs',hl,same_layer hb (unit_ne d.square.anchor)
    (unit_ne f.square.anchor) hp]
  rfl

end Frame

theorem Common.secondary_inverse (o : Common P h) (hn : fill (P*P) h≠P*P)
    (he : (4*classes P-3)*P.card=(2*classes P-1)*(P*P).card) (Q : Finset ℂ) :
    (UnitSet Q ∧ (Q*Q).card<2*Q.card ∧ P*P=Q*Q) ↔
    ((P*P).card < 2*Q.card ∧ ∃ z∈roots h, Q⊆P.image (z*·)) := by
  obtain ⟨a,g,b,w,hb,hb',_,hf⟩ := o.half hn he
  have f := w.frame o
  rw [layer_lift f.pos (unit_ne f.anchor),layer_lift hb (unit_ne f.anchor)] at hf
  have hd : b∣h := ⟨2,by rw [hb',mul_comm]⟩
  have hr : P=front a g h (classes P) b := hf
  conv_lhs => rw [hr]
  conv_rhs => rw [hr,f.front_count hb hd,show roots h=roots (2*b) by rw [hb']]
  exact f.front_inverse hb hd Q

theorem Common.secondary_codes (o : Common P h) (hn : fill (P*P) h≠P*P)
    (he : (4*classes P-3)*P.card=(2*classes P-1)*(P*P).card)
    (hm : (codes P).card+5≤2*P.card) (Q : Finset ℂ) :
    (UnitSet Q ∧ (codes Q).card+5≤2*Q.card ∧ codes P=codes Q) ↔
    ((codes P).card+5 ≤ 2*Q.card ∧ ∃ z∈roots h, Q⊆P.image (z*·)) := by
  have hp := (unit_frame o.unit (by rwa [card_lines])).1
  have hc := codes_eq_square o.unit hm
  constructor
  · rintro ⟨hu,hq,hq'⟩
    have hx := hq'
    rw [hp,(unit_frame hu (by rwa [card_lines])).1] at hx
    have he' : P*P=Q*Q := by
      simpa [image_image] using congrArg (fun S : Finset ℂ => S.image (-·)) hx
    have hh := codes_eq_square hu hq
    exact ⟨by rwa [hq'],((o.secondary_inverse hn he Q).mp ⟨hu,by omega,he'⟩).2⟩
  rintro ⟨hq,hs⟩
  obtain ⟨hu,_,he'⟩ := (o.secondary_inverse hn he Q).mpr ⟨by omega,hs⟩
  have hl := codes_le_square hu
  rw [←he'] at hl
  refine ⟨hu,by omega,?_⟩
  rw [hp,(unit_frame hu (by rw [card_lines];omega)).1,he']

end Directions.Corona
