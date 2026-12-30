module

public import Lift30.Background.Orders.Corona28Stack

/-!
# A single deletion rule for the entire non-torsion classification

Take any infinite-order stack. Prescribe the points E in its first
polygon and delete d arbitrary points elsewhere. The sole constraint
is |EE|+2d < 2|E|. This also covers the case of full product support.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P E : Finset ℂ} {h t i j : ℕ} {a g x y z : ℂ}

/-- Points of the first polygon. -/
def tip (P : Finset ℂ) (a : ℂ) (h : ℕ) := P ∩ layer h a

/-- Missing points outside the first polygon. -/
def loss (P : Finset ℂ) (a g : ℂ) (h t : ℕ) :=
  ((stack a g h t \ layer h a) \ P).card

/-- Exact admissibility condition on deletions. -/
structure Cut (P : Finset ℂ) (a g : ℂ) (h t : ℕ) : Prop where
  frame : Frame a g h t
  sub : P⊆stack a g h t
  budget : (tip P a h * tip P a h).card + 2*loss P a g h t < 2*(tip P a h).card

theorem Frame.tip_eq (f : Frame a g h t) (hs : P⊆stack a g h t) :
    tip P a h = cell P (phase a) := by
  ext z
  rw [tip,mem_inter,mem_cell]
  exact and_congr_right fun hz => f.first_iff (hs hz)

theorem Frame.loss_eq (f : Frame a g h t) (hs : P⊆stack a g h t) :
    P.card + loss P a g h t = (t-1)*h + (tip P a h).card := by
  have hh : P \ layer h a ⊆ stack a g h t \ layer h a := sdiff_subset_sdiff hs Subset.rfl
  have hc := card_sdiff_add_card_eq_card hh
  have hd := card_sdiff_add_card_eq_card f.first_sub
  rw [card_layer f.pos (unit_ne f.anchor),f.stack_card] at hd
  have he : (stack a g h t \ layer h a) \ (P \ layer h a) = (stack a g h t \ layer h a) \ P := by
    ext z
    simp only [mem_sdiff]
    tauto
  rw [he] at hc
  have ha := card_inter_add_card_sdiff P (layer h a)
  unfold loss tip
  rw [Nat.sub_mul,one_mul]
  omega

theorem Frame.tip_square (f : Frame a g h t) (P : Finset ℂ) :
    tip P a h * tip P a h ⊆ layer h (a^2) := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  rw [mem_layer f.pos (unit_ne f.square.anchor),mul_pow,
    (mem_layer f.pos (unit_ne f.anchor)).mp (mem_inter.mp hx).2,
    (mem_layer f.pos (unit_ne f.anchor)).mp (mem_inter.mp hy).2,←mul_pow,pow_two]

namespace Cut

variable (c : Cut P a g h t)
include c

theorem unit : UnitSet P := fun _ hx => c.frame.unit _ (c.sub hx)

theorem tip_unit : UnitSet (tip P a h) := fun _ hx => c.unit _ (mem_inter.mp hx).1

theorem tip_pos : 0<(tip P a h).card := by have := c.budget;omega

theorem tip_size : (tip P a h).card≤h := by
  have hh := card_le_card (show tip P a h ⊆ layer h a from inter_subset_right)
  rwa [card_layer c.frame.pos (unit_ne c.frame.anchor)] at hh

theorem tip_large : 2*loss P a g h t < (tip P a h).card := by
  have := c.budget
  have := left_size c.tip_unit (card_pos.mp c.tip_pos) (tip P a h)
  omega

theorem point_count : P.card + loss P a g h t = (t-1)*h + (tip P a h).card :=
  c.frame.loss_eq c.sub

theorem others (hi : i<t) (hp : 0 < i) :
    h ≤ (tip P (a*g^i) h).card + loss P a g h t := by
  have hs : layer h (a*g^i) \ P ⊆ (stack a g h t \ layer h a) \ P := by
    intro z hz
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨Frame.layer_sub hi hz,
      disjoint_left.mp (c.frame.first_disjoint hp) hz⟩,hz'⟩
  have hc := card_le_card hs
  have hh := card_inter_add_card_sdiff (layer h (a*g^i)) P
  rw [card_layer c.frame.pos (unit_ne (c.frame.coord_unit i)),inter_comm] at hh
  unfold tip loss
  omega

theorem occupied (hi : i<t) : (tip P (a*g^i) h).Nonempty := by
  by_cases hz : i=0
  · simpa [hz] using card_pos.mp c.tip_pos
  have := c.others hi (Nat.pos_of_ne_zero hz)
  have := c.tip_large
  have := c.tip_size
  exact card_pos.mp (by omega)

theorem phases :
    P.image phase = (range t).image (fun i : ℕ => phase a+i*phase g) := by
  ext q
  constructor
  · intro hq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hq
    obtain ⟨i,hi,hx⟩ := mem_stack.mp (c.sub hx)
    exact mem_image.mpr ⟨i,mem_range.mpr hi,(c.frame.coord_phase hx).symm⟩
  intro hq
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
  obtain ⟨x,hx⟩ := c.occupied (mem_range.mp hi)
  obtain ⟨hx,hy⟩ := mem_inter.mp hx
  exact mem_image.mpr ⟨x,hx,c.frame.coord_phase hy⟩

theorem width : classes P=t := by
  rw [classes,c.phases,card_image_of_injective _ c.frame.coord_inj,card_range]

theorem fill_eq : fill P h = stack a g h t := by
  ext z
  rw [in_fill c.frame.pos,mem_stack]
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨i,hi,hx⟩ := mem_stack.mp (c.sub hx)
    refine ⟨i,hi,?_⟩
    rw [mem_layer c.frame.pos (unit_ne (c.frame.coord_unit i)),←he]
    exact (mem_layer c.frame.pos (unit_ne (c.frame.coord_unit i))).mp hx
  rintro ⟨i,hi,hz⟩
  obtain ⟨x,hx⟩ := c.occupied hi
  obtain ⟨hx,hx'⟩ := mem_inter.mp hx
  exact ⟨x,hx,layer_orbit c.frame.pos (unit_ne (c.frame.coord_unit i)) _ hx' _ hz⟩

theorem pair (hi : i<t) (hj : j<t) (hp : 0 < j) :
    h < (tip P (a*g^i) h).card + (tip P (a*g^j) h).card := by
  have := c.others hj hp
  have := c.tip_large
  have := c.tip_size
  by_cases hz : i=0
  · simp only [hz,pow_zero,mul_one]
    omega
  have := c.others hi (Nat.pos_of_ne_zero hz)
  omega

theorem all_except_first (hi : i<2*t-1) (hp : 0 < i) :
    layer h (a^2*g^i) ⊆ P*P := by
  let j := min i (t-1)
  let k := i-j
  have ht := c.frame.width
  have hj : j<t := by unfold j;omega
  have hk : k<t := by unfold k j;omega
  have hj' : 0<j := by unfold j;omega
  have he : i=k+j := by unfold k j;omega
  rw [he,←layer_full c.frame.pos c.frame.anchor c.frame.step
    (show tip P (a*g^k) h⊆_ from inter_subset_right)
    (show tip P (a*g^j) h⊆_ from inter_subset_right) (c.pair hk hj hj')]
  exact mul_subset_mul inter_subset_left inter_subset_left

theorem products :
    P*P = (stack (a^2) g h (2*t-1) \ layer h (a^2)) ∪ (tip P a h * tip P a h) := by
  apply Subset.antisymm
  · intro z hz
    by_cases he : z∈layer h (a^2)
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
      obtain ⟨hx',hy'⟩ := c.frame.product_first (c.sub hx) (c.sub hy) he
      exact mem_union.mpr (.inr (mul_mem_mul (mem_inter.mpr ⟨hx,hx'⟩) (mem_inter.mpr ⟨hy,hy'⟩)))
    exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨c.frame.prod ▸ mul_subset_mul c.sub c.sub hz,he⟩))
  refine union_subset ?_ (mul_subset_mul inter_subset_left inter_subset_left)
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  obtain ⟨i,hi,hi'⟩ := mem_stack.mp hz
  have hp : 0 < i := by
    by_contra! hn
    exact hz' (by simpa [Nat.eq_zero_of_le_zero hn] using hi')
  exact c.all_except_first hi hp hi'

theorem product_count :
    (P*P).card = (2*t-2)*h + (tip P a h * tip P a h).card := by
  have hd : Disjoint (stack (a^2) g h (2*t-1) \ layer h (a^2))
      (tip P a h * tip P a h) := sdiff_disjoint.mono_right (c.frame.tip_square _)
  have ht := c.frame.width
  rw [c.products,card_union_of_disjoint hd,card_sdiff_of_subset c.frame.square.first_sub,
    c.frame.square.stack_card,card_layer c.frame.pos (unit_ne c.frame.square.anchor),
    show 2*t-1=2*t-2+1 by omega,Nat.succ_mul,Nat.add_sub_cancel]

theorem small : (P*P).card<2*P.card := by
  have hp := c.point_count
  have hc := c.budget
  rw [c.product_count,show 2*t-2=2*(t-1) by omega,mul_assoc]
  omega


end Cut

end Directions.Corona
