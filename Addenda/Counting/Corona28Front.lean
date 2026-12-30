module

public import Addenda.Counting.Corona28Secondary

/-!
# A complete smaller polygon at the endpoint

For each divisor b of h replace the first h-gon by a regular b-gon.
This includes the first defective equality b=h/2. Any sufficiently
large subset of this configuration determines its entire product set.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P Q E : Finset ℂ} {h b t n : ℕ} {a g x y z : ℂ}

def front (a g : ℂ) (h t b : ℕ) :=
  (stack a g h t \ layer h a) ∪ layer b a

theorem layer_divisor (hh : 0<h) (hb : 0<b) (hd : b∣h) (ha : a≠0) :
    layer b a ⊆ layer h a := by
  intro z hz
  rw [mem_layer hh ha]
  obtain ⟨k,rfl⟩ := hd
  rw [pow_mul,pow_mul,(mem_layer hb ha).mp hz]

theorem layer_square (hb : 0<b) (ha : ‖a‖=1)
    (hs : E⊆layer b a) (hc : b<2*E.card) : E*E=layer b (a^2) := by
  simpa using layer_full (A:=E) (B:=E) (i:=0) (j:=0) hb ha (g:=1) norm_one
    (by simpa using hs) (by simpa using hs) (by omega)

theorem layer_lift (hh : 0<h) (ha : a≠0) :
    lift h {a^h}=layer h a := by
  ext z
  rw [mem_lift hh,mem_singleton,mem_layer hh ha]

theorem rotate_layer (a z : ℂ) (h : ℕ) :
    (layer h a).image (z*·) = layer h (z*a) := by
  rw [layer,layer,image_image]
  exact image_congr fun _ _ => (mul_assoc ..).symm

theorem rotate_front (hz : z≠0) (a g : ℂ) (h t b : ℕ) :
    (front a g h t b).image (z*·) = front (z*a) g h t b := by
  rw [front,front,image_union,image_sdiff _ _ (mul_right_injective₀ hz),stack_rotate,
    rotate_layer,rotate_layer]

namespace Frame

variable (f : Frame a g h t)
include f

theorem front_sub (hb : 0<b) (hd : b∣h) :
    front a g h t b ⊆ stack a g h t :=
  union_subset sdiff_subset ((layer_divisor f.pos hb hd (unit_ne f.anchor)).trans f.first_sub)

theorem front_size (hb : 0<b) (hd : b∣h) :
    (front a g h t b).card=(t-1)*h+b := by
  have hx : Disjoint (stack a g h t \ layer h a) (layer b a) :=
    sdiff_disjoint.mono_right (layer_divisor f.pos hb hd (unit_ne f.anchor))
  rw [front,card_union_of_disjoint hx,f.outside,card_layer hb (unit_ne f.anchor)]

theorem front_tip (hb : 0<b) (hd : b∣h) :
    tip (front a g h t b) a h = layer b a := by
  ext z
  rw [tip,front,mem_inter,mem_union,mem_sdiff]
  exact ⟨fun hz => hz.1.resolve_left (fun hn => hn.2 hz.2),
    fun hz => ⟨.inr hz,layer_divisor f.pos hb hd (unit_ne f.anchor) hz⟩⟩

theorem front_cut (hb : 0<b) (hd : b∣h) :
    Cut (front a g h t b) a g h t := by
  apply (f.budget_iff (f.front_sub hb hd)).mpr
  have he := layer_square hb f.anchor (E:=layer b a) Subset.rfl
    (by rw [card_layer hb (unit_ne f.anchor)];omega)
  rw [f.front_tip hb hd,he,card_layer hb (unit_ne f.square.anchor),f.front_size hb hd,
    show 2*t-2=2*(t-1) by omega,mul_assoc]
  omega

theorem front_products (hb : 0<b) (hd : b∣h) :
    front a g h t b * front a g h t b = front (a^2) g h (2*t-1) b := by
  have he := layer_square hb f.anchor (E:=layer b a) Subset.rfl
    (by rw [card_layer hb (unit_ne f.anchor)];omega)
  rw [(f.front_cut hb hd).products,f.front_tip hb hd,he]
  rfl

theorem front_count (hb : 0<b) (hd : b∣h) :
    (front a g h t b * front a g h t b).card=(2*t-2)*h+b := by
  rw [f.front_products hb hd,f.square.front_size hb hd,show 2*t-1-1=2*t-2 by omega]

theorem front_dense (hb : 0<b) (hd : b∣h) (hs : Q⊆front a g h t b)
    (hm : (2*t-2)*h+b < 2*Q.card) :
    Cut Q a g h t ∧ tip Q a h * tip Q a h = layer b (a^2) := by
  have ht := hs.trans (f.front_sub hb hd)
  have he : tip Q a h ⊆ layer b a := by
    rw [←f.front_tip hb hd]
    exact inter_subset_inter hs Subset.rfl
  have hl := f.loss_eq ht
  have hw := hm
  rw [show 2*t-2=2*(t-1) by omega,mul_assoc] at hw
  have hh := layer_square hb f.anchor he (by omega)
  exact ⟨(f.budget_iff ht).mpr (by rwa [hh,card_layer hb (unit_ne f.square.anchor)]),hh⟩

end Frame

end Directions.Corona
