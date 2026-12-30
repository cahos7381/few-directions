module

public import Lift30.Background.Orders.Corona28Half

/-!
# Equal-step stacks of regular polygons

This file records membership, phase coordinates and the product rule
for the ambient configuration used in both directions of the theorem.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P : Finset ℂ} {h t i j : ℕ} {a g x y z : ℂ}

/-- The full stack with start a, step g, order h and length t. -/
def stack (a g : ℂ) (h t : ℕ) := (layers g h t).image (a*·)

/-- Parameters of an infinite-order stack. -/
structure Frame (a g : ℂ) (h t : ℕ) : Prop where
  anchor : ‖a‖=1
  step : ‖g‖=1
  infinite : Aperiodic g
  pos : 0<h
  width : 2≤t

theorem Track.frame (w : Track P a g) (o : Common P h) :
    Frame a g h (classes P) :=
  ⟨o.unit _ w.start,w.unit,w.infinite,o.pos,o.width⟩

theorem mem_stack : x∈stack a g h t ↔ ∃ i<t, x∈layer h (a*g^i) := by
  rw [stack,mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,hi,u,hu,rfl⟩ := mem_layers.mp hx
    exact ⟨i,hi,mem_image.mpr ⟨u,hu,mul_assoc ..⟩⟩
  rintro ⟨i,hi,hx⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  exact ⟨_,mem_layers.mpr ⟨i,hi,u,hu,rfl⟩,(mul_assoc ..).symm⟩

theorem layer_orbit (hh : 0<h) (ha : a≠0) : InOrbit (layer h a) h :=
  fun _ hx _ hy => ((mem_layer hh ha).mp hx).trans ((mem_layer hh ha).mp hy).symm

theorem layer_phase (hh : 0<h) (ha : ‖a‖=1) (hx : x∈layer h a) : phase x=phase a :=
  (phase_eq (layer_unit hh ha hx) ha).mpr ⟨_,hh,(mem_layer hh (unit_ne ha)).mp hx⟩

theorem layer_mul_mem (hh : 0<h) (ha : a≠0) (hg : g≠0)
    (hx : x∈layer h (a*g^i)) (hy : y∈layer h (a*g^j)) :
    x*y∈layer h (a^2*g^(i+j)) := by
  rw [mem_layer hh (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hg)),mul_pow,
    (mem_layer hh (mul_ne_zero ha (pow_ne_zero _ hg))).mp hx,
    (mem_layer hh (mul_ne_zero ha (pow_ne_zero _ hg))).mp hy,←mul_pow,
    mul_mul_mul_comm a (g^i),pow_two,pow_add]

theorem layer_full {A B : Finset ℂ} (hh : 0<h) (ha : ‖a‖=1) (hg : ‖g‖=1)
    (hx : A⊆layer h (a*g^i)) (hy : B⊆layer h (a*g^j)) (hs : h<A.card+B.card) :
    A*B = layer h (a^2*g^(i+j)) := by
  have hu : ‖a*g^i‖=1 := by rw [norm_mul,ha,norm_pow,hg,one_pow,one_mul]
  have hv : ‖a*g^j‖=1 := by rw [norm_mul,ha,norm_pow,hg,one_pow,one_mul]
  have hw : ‖a^2*g^(i+j)‖=1 := by rw [norm_mul,norm_pow,ha,norm_pow,hg,one_pow,one_pow,one_mul]
  have ha' := card_le_card hx
  have hb' := card_le_card hy
  rw [card_layer hh (unit_ne hu)] at ha'
  rw [card_layer hh (unit_ne hv)] at hb'
  have ho : InOrbit A h := fun _ hp _ hq => layer_orbit hh (unit_ne hu) _ (hx hp) _ (hx hq)
  have hp : InOrbit B h := fun _ hp _ hq => layer_orbit hh (unit_ne hv) _ (hy hp) _ (hy hq)
  have hc := ho.full_card hp (fun _ hz => layer_unit hh hu (hx hz))
    (fun _ hz => layer_unit hh hv (hy hz)) hh (card_pos.mp (by omega)) (card_pos.mp (by omega)) hs
  apply eq_of_subset_of_card_le _ (by rw [hc,card_layer hh (unit_ne hw)])
  intro z hz
  obtain ⟨a',ha',b',hb',rfl⟩ := mem_mul.mp hz
  exact layer_mul_mem hh (unit_ne ha) (unit_ne hg) (hx ha') (hy hb')

namespace Frame

variable (f : Frame a g h t)
include f

theorem square : Frame (a^2) g h (2*t-1) :=
  ⟨by rw [norm_pow,f.anchor,one_pow],f.step,f.infinite,f.pos,by have := f.width;omega⟩

theorem coord_unit (i : ℕ) : ‖a*g^i‖=1 := by
  rw [norm_mul,f.anchor,norm_pow,f.step,one_pow,one_mul]

theorem coord_phase (hx : x∈layer h (a*g^i)) : phase x=phase a+i*phase g := by
  rw [layer_phase f.pos (f.coord_unit _) hx,phase_mul f.anchor (by rw [norm_pow,f.step,one_pow]),
    phase_pow f.step]

theorem coord_inj : Function.Injective (fun i : ℕ => phase a+i*phase g) := by
  intro i j he
  exact Nat.cast_injective (mul_right_cancel₀ ((aperiodic_iff f.step).mp f.infinite)
    (add_left_cancel he))

theorem disjoint (hne : i≠j) : Disjoint (layer h (a*g^i)) (layer h (a*g^j)) :=
  disjoint_left.mpr fun _ hx hy => hne (f.coord_inj ((f.coord_phase hx).symm.trans (f.coord_phase hy)))

theorem first_disjoint (hi : 0 < i) : Disjoint (layer h (a*g^i)) (layer h a) := by
  simpa using f.disjoint hi.ne'

omit f in
theorem layer_sub (hi : i<t) : layer h (a*g^i)⊆stack a g h t :=
  fun _ hx => mem_stack.mpr ⟨_,hi,hx⟩

theorem first_sub : layer h a ⊆ stack a g h t := by
  simpa using layer_sub (a:=a) (g:=g) (h:=h) (show 0<t by have := f.width;omega)

theorem unit : UnitSet (stack a g h t) := by
  intro z hz
  obtain ⟨i,_,hz⟩ := mem_stack.mp hz
  exact layer_unit f.pos (f.coord_unit _) hz

theorem stack_card : (stack a g h t).card = t*h := by
  rw [stack,card_image_of_injective _ (mul_right_injective₀ (unit_ne f.anchor)),
    layers_size f.pos (unit_ne f.step) (f.infinite.distinct f.pos t) le_rfl]

theorem prod : stack a g h t * stack a g h t = stack (a^2) g h (2*t-1) := by
  rw [stack,stack,←layers_mul f.pos (show 0<t by have := f.width;omega)]
  ext z
  rw [mem_mul,mem_image]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    obtain ⟨x',hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
    exact ⟨_,mul_mem_mul hx' hy',by rw [pow_two,mul_mul_mul_comm a a]⟩
  rintro ⟨z,hz,rfl⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  exact ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,by rw [pow_two,mul_mul_mul_comm a x]⟩

theorem first_iff (hx : x∈stack a g h t) : x∈layer h a ↔ phase x=phase a := by
  constructor
  · exact layer_phase f.pos f.anchor
  obtain ⟨i,hi,hx⟩ := mem_stack.mp hx
  intro he
  have hz : i=0 := f.coord_inj (by simpa [he] using (f.coord_phase hx).symm)
  simpa [hz] using hx

theorem product_first (hx : x∈stack a g h t) (hy : y∈stack a g h t)
    (hz : x*y∈layer h (a^2)) : x∈layer h a ∧ y∈layer h a := by
  obtain ⟨i,hi,hx⟩ := mem_stack.mp hx
  obtain ⟨j,hj,hy⟩ := mem_stack.mp hy
  have hm := layer_mul_mem f.pos (unit_ne f.anchor) (unit_ne f.step) hx hy
  have h₀ : i+j=0 := by
    by_contra hn
    exact disjoint_left.mp (f.square.first_disjoint (Nat.pos_of_ne_zero hn)) hm hz
  have hi' : i=0 := by omega
  have hj' : j=0 := by omega
  exact ⟨by simpa [hi'] using hx, by simpa [hj'] using hy⟩

end Frame

end Directions.Corona
