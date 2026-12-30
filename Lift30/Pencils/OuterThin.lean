/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.OuterStack
/-!
# Small angular fibres without a parity assumption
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


theorem Thin.two_limit (t : Thin P 2) : P.card≤2*Corona.classes P := by
  apply card_le_mul_card_image (f:=φ) P 2
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact t.cap hx

theorem cut_border (t : Thin P 2) (hn : 9≤P.card) (c : Corona.Cut P a g h (k+2)) :
    Border P a g h k := by
  have hc := t.two_limit
  rw [c.width] at hc
  have hh : h≤2 := by
    by_contra! he
    have hw := Nat.mul_le_mul_left (k+1) (by omega : 3≤h)
    have hp := c.point_count
    rw [show k+2-1=k+1 by omega] at hp
    have := c.tip_large
    omega
  have hzero : Corona.loss P a g h (k+2)=0 := by
    have := c.tip_large
    have := c.tip_size
    omega
  refine ⟨c.frame,by omega,c.sub,card_pos.mp c.tip_pos,c.occupied (by omega),?_⟩
  intro i hi hj x hx
  have hs : stack a g h (k+2) \ Directions.layer h a ⊆ P :=
    sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hzero)
  exact hs (mem_sdiff.mpr ⟨mem_stack.mpr ⟨_,by omega,hx⟩,
    disjoint_left.mp (c.frame.first_disjoint hi) hx⟩)

theorem spine_all (t : Thin P 2) (hn : 9≤P.card) (he : (products P).card+3=2*P.card) :
    ∃ a g k d₀, Spine P a g k d₀ := by
  have hi := t.two_limit
  rw [prod_card] at he
  obtain ⟨a,g,h,k,hf⟩ := fringe t.unit (by omega) he.le
  have o : Border P a g h k := hf.elim (cut_border t hn) id
  have hh := border_two o t
  have ha := from_tip o.frame.anchor o.frame.pos o.first
  have hb := from_tip (o.frame.coord_unit _) o.frame.pos o.last
  have hv : h=1 ∨ (h=2 ∧ (tip P a h).card+(tip P (a*g^(k+1)) h).card=3) := by
    have := o.test.mp he
    obtain ⟨⟨_,_,_,_,_⟩,_,_,_⟩ := ha
    obtain ⟨⟨_,_,_,_,_⟩,_,_,_⟩ := hb
    omega
  obtain ⟨_,_,o',hl,hr⟩ := o.align hv
  obtain ⟨_,_,hb⟩ := o'.spine hh hl hr
  exact ⟨_,_,_,_,hb⟩

theorem transfer_count (f : ℝ → ℂ) (L : ℂ → ℂ) (hu : ∀ x, ‖f x‖=1)
    (hv : Set.InjOn (fun z : ℂ => f z.re) ↑P) (hl : Set.InjOn L ↑(codes P))
    (he : ∀ x∈P, ∀ y∈P, x≠y → L (code (x-y))=f x.re*f y.re) :
    (products (picture P f)).card=(codes P).card := by
  have hs : (codes P).image L ⊆ products (picture P f) := by
    intro z hz
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_codes.mp hv'
    rw [he _ hx _ hy hn]
    exact included (picture_unit _ hu) (mem_image_of_mem _ hx)
      (mem_image_of_mem _ hy) fun h => hn (hv hx hy h)
  rw [Subset.antisymm (transfer f L hu he) hs,card_image_of_injOn hl]

end Directions.BandGap.Lift.Drop.Gram.Three
