module

public import Lift30.Background.Orders.Corona28Cut

/-!
# Complete classification when at least two rational-angle classes occur

Both implications are proved. The product theorem has no additive
slack. The direction theorem uses the existing diagonal completion
lemma, hence assumes five units of slack.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise

namespace Directions.Corona

open Phase Turn.Petals Turn.Shapes

variable {P : Finset ℂ} {h t i j : ℕ} {a g : ℂ}

theorem Frame.cell_eq (f : Frame a g h t) (hs : P⊆stack a g h t) (i : ℕ) :
    cell P (phase a+i*phase g) = tip P (a*g^i) h := by
  ext z
  rw [mem_cell,tip,mem_inter]
  apply and_congr_right
  intro hz
  constructor
  · obtain ⟨j,_,hz'⟩ := mem_stack.mp (hs hz)
    intro he
    have hj : j=i := f.coord_inj ((f.coord_phase hz').symm.trans he)
    rwa [←hj]
  exact f.coord_phase

theorem Cut.common (c : Cut P a g h t) : Common P h := by
  refine ⟨c.unit,c.frame.pos,c.width.symm ▸ c.frame.width,c.small,?_,?_⟩
  · intro x hx
    rw [c.phases] at hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [c.frame.cell_eq c.sub]
    exact fun _ hz _ hw => layer_orbit c.frame.pos (unit_ne (c.frame.coord_unit i))
      _ (mem_inter.mp hz).2 _ (mem_inter.mp hw).2
  intro x hx y hy hn
  rw [c.phases] at hx hy
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  rw [c.frame.cell_eq c.sub,c.frame.cell_eq c.sub]
  by_cases h : j=0
  · have h' : 0 < i := Nat.pos_of_ne_zero fun hi => hn (by rw [h,hi])
    rw [add_comm]
    exact c.pair (mem_range.mp hj) (mem_range.mp hi) h'
  exact c.pair (mem_range.mp hi) (mem_range.mp hj) (Nat.pos_of_ne_zero h)

theorem Common.cut (o : Common P h) : ∃ a g:ℂ, Cut P a g h (classes P) := by
  by_cases he : fill (P*P) h=P*P
  · obtain ⟨a,g,w⟩ := o.track
    have f := w.frame o
    have hs := w.containment o
    have hn := o.complete_iff.mp he
    have ht := f.loss_eq hs
    have hc := card_le_card (f.tip_square P)
    rw [card_layer f.pos (unit_ne f.square.anchor)] at hc
    have hw := o.width
    rw [show classes P = classes P-1+1 by omega,Nat.succ_mul (classes P-1) h] at hn
    exact ⟨a,g,f,hs,by omega⟩
  obtain ⟨e,he',hmin⟩ := o.least
  obtain ⟨a,g,w,rfl⟩ := (o.edge he he' hmin).track o he'
  have f := w.frame o
  have hs := w.containment o
  have ht := f.loss_eq hs
  obtain ⟨d,hd,hd'⟩ := o.defect he he' hmin
  refine ⟨a,g,f,hs,?_⟩
  rw [f.tip_eq hs] at ht ⊢
  omega

/-- An exact finite product theorem, with no "sufficiently large" clause. -/
theorem product_classification (P : Finset ℂ) (t : ℕ) :
    (UnitSet P ∧ classes P=t ∧ 2≤t ∧ (P*P).card<2*P.card) ↔
    ∃ (a g:ℂ) (h:ℕ), Cut P a g h t := by
  constructor
  · rintro ⟨hu,rfl,ht,hm⟩
    obtain ⟨h,o⟩ := common hu hm ht
    obtain ⟨a,g,hc⟩ := o.cut
    exact ⟨a,g,h,hc⟩
  rintro ⟨a,g,h,c⟩
  exact ⟨c.unit,c.width,c.frame.width,c.small⟩

/-- The five-unit condition is needed only to pass to directions. -/
def Deep (P : Finset ℂ) (a g : ℂ) (h t : ℕ) :=
  (tip P a h * tip P a h).card + 2*loss P a g h t + 5 ≤ 2*(tip P a h).card

theorem Cut.deep_iff (c : Cut P a g h t) :
    Deep P a g h t ↔ (P*P).card+5≤2*P.card := by
  have hn := c.point_count
  rw [Deep,c.product_count,show 2*t-2=2*(t-1) by omega,mul_assoc]
  omega

theorem codes_le_square (hu : UnitSet P) : (codes P).card≤(P*P).card := by
  have hs : products P ⊆ P*P := by
    intro z hz
    obtain ⟨x,hx,y,hy,_,rfl⟩ := (mem_products hu).mp hz
    exact mul_mem_mul hx hy
  rw [←prod_card]
  exact card_le_card hs

theorem codes_eq_square (hu : UnitSet P) (hm : (codes P).card+5≤2*P.card) :
    (codes P).card = (P*P).card := by
  rw [(unit_frame hu (by rwa [card_lines])).1,card_image_of_injective _ neg_injective]

theorem Cut.codes_eq (c : Cut P a g h t) (hd : Deep P a g h t) :
    codes P = ((stack (a^2) g h (2*t-1) \ layer h (a^2)) ∪
      (tip P a h * tip P a h)).image (-·) := by
  have hs := c.deep_iff.mp hd
  have hm := codes_le_square c.unit
  rw [(unit_frame c.unit (by rw [card_lines];omega)).1,c.products]

/-- The geometric direction theorem on the normalized rim. -/
theorem direction_classification (P : Finset ℂ) (t : ℕ) :
    (UnitSet P ∧ classes P=t ∧ 2≤t ∧ (codes P).card+5≤2*P.card) ↔
    ∃ (a g:ℂ) (h:ℕ), Cut P a g h t ∧ Deep P a g h t := by
  constructor
  · rintro ⟨hu,rfl,ht,hm⟩
    have he := codes_eq_square hu hm
    obtain ⟨h,o⟩ := common hu (by omega) ht
    obtain ⟨a,g,hc⟩ := o.cut
    exact ⟨a,g,h,hc,hc.deep_iff.mpr (by omega)⟩
  rintro ⟨a,g,h,c,hd⟩
  have := c.deep_iff.mp hd
  have := codes_le_square c.unit
  exact ⟨c.unit,c.width,c.frame.width,by omega⟩

end Directions.Corona
