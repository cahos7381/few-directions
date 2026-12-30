/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FringeSmall

/-!
# An ordinary-product test whenever some deletion is away from the first layer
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


def DeepCut (K : IntermediateField ℚ ℝ) (P : Finset ℂ) : Prop :=
  ∃ a g h k, Corona.Cut P a g h k ∧ Compatible K h g ∧ 0<Corona.loss P a g h k ∧
    (tip P a h * tip P a h).card+2*Corona.loss P a g h k+3=2*(tip P a h).card

def SingleCut (K : IntermediateField ℚ ℝ) (P : Finset ℂ) : Prop :=
  ∃ a g h k, 5≤h ∧ CriticalEnd P a g h k ∧ Compatible K h g

def ThreeStack (K : IntermediateField ℚ ℝ) (P : Finset ℂ) : Prop :=
  SmallStack K P ∨ SingleCut K P ∨ DeepCut K P

theorem ordinary_count (c : Corona.Cut P a g h k) :
    (P*P).card+3=2*P.card ↔
      (tip P a h * tip P a h).card+2*Corona.loss P a g h k+3=2*(tip P a h).card := by
  have := c.point_count
  have := c.frame.width
  rw [c.product_count,show 2*k-2=2*(k-1) by omega,mul_assoc]
  omega

theorem DeepCut.result (o : DeepCut K P) :
    UnitSet P ∧ Over K P ∧ (codes P).card+3=2*P.card ∧ P*P=products P := by
  obtain ⟨a,g,h,k,c,hg,hl,he⟩ := o
  have h₁ := card_le_card (products_sub_square c.tip_unit)
  have h₂ := left_size c.tip_unit (card_pos.mp c.tip_pos) (tip P a h)
  have h₃ := c.tip_size
  have h₄ := c.frame.width
  have h₅ : h≤(flank P a g h k).card+Corona.loss P a g h k := c.others (by omega) (by omega)
  have h₆ := (last_stats c).dense (by omega)
  have ht : (codes P).card+3=2*P.card := by
    rw [ends_iff c,h₆,prod_card,codes_eq_square c.tip_unit (by rw [←prod_card];omega)]
    omega
  have hc := (ordinary_count c).mpr he
  refine ⟨c.unit,hg.over (unit_ne c.frame.anchor) c.sub,ht,?_⟩
  exact (eq_of_subset_of_card_le (products_sub_square c.unit) (by rw [prod_card];omega)).symm

theorem SingleCut.result (o : SingleCut K P) :
    UnitSet P ∧ Over K P ∧ (codes P).card+3=2*P.card := by
  obtain ⟨a,g,h,k,hh,c,hg⟩ := o
  exact ⟨c.unit,hg.over (unit_ne c.frame.anchor) c.sub,c.count hh⟩

theorem ThreeStack.result (o : ThreeStack K P) :
    UnitSet P ∧ Over K P ∧ (codes P).card+3=2*P.card := by
  rcases o with o|o|o
  · exact o.result
  · exact o.result
  obtain ⟨hu,hp,hm,_⟩ := o.result
  exact ⟨hu,hp,hm⟩

theorem small_or_single (o : Fringe P a g h k) (hk : 2≤k) (hb : Compatible K h g)
    (he : (codes P).card+3=2*P.card) (hl : Corona.loss P a g h (k+2)=0) :
    ThreeStack K P := by
  by_cases hh : 5≤h
  · have hC := o.outside
    have hi := from_tip (o.frame.coord_unit _) o.frame.pos o.last
    have h₁ := hi.bound
    have h₂ := hi.dense (by omega)
    have h₃ := o.balance.mp he
    exact .inr (.inl ⟨_,_,_,_,hh,⟨o.border hk (by omega),by omega,by omega⟩,hb⟩)
  have hf := o.frame.pos
  obtain ⟨hr,ha⟩ := (o.small hk (by omega)).mp he
  exact .inl ⟨_,_,_,_,hr,hb,ha⟩

theorem full_product_stack (hn : 5≤Corona.classes P) (hu : UnitSet P) (hp : Over K P)
    (he : (codes P).card+3=2*P.card) (hv : P*P=products P) : ThreeStack K P := by
  have h₁ : (P*P).card+3=2*P.card := by rw [hv,prod_card,he]
  obtain ⟨a,g,h,c⟩ := (product_classification P (Corona.classes P-2+2)).mp
    ⟨hu,by omega,by omega,by omega⟩
  have h₂ : 5≤P.card := hn.trans card_image_le
  have hg := compatible c hp h₂
  rcases Nat.eq_zero_or_pos (Corona.loss P a g h (Corona.classes P-2+2)) with hl|hl
  · exact small_or_single (.inl c) (by omega) hg he hl
  exact .inr (.inr ⟨_,_,_,_,c,hg,hl,(ordinary_count c).mp h₁⟩)

theorem stack_three (hn : 5≤Corona.classes P) :
    (UnitSet P ∧ Over K P ∧ (codes P).card+3=2*P.card) ↔ ThreeStack K P := by
  refine ⟨?_,ThreeStack.result⟩
  rintro ⟨hu,hp,he⟩
  have h₁ : 5≤P.card := hn.trans card_image_le
  obtain ⟨a,g,h,k,o⟩ := fringe hu hn he.le
  have hg := o.compatible hp h₁
  have hk := o.length hn
  by_cases hh : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=6
  · obtain ⟨hr,ha⟩ := (o.small hk hh).mp he
    exact .inl ⟨_,_,_,_,hr,hg,ha⟩
  have hh' : 5≤h := by have := o.frame.pos;omega
  rcases o.split hk hh' he with ⟨ha,hb⟩|hc|hc
  · exact full_product_stack hn hu hp he (o.saturated ha hb)
  · exact .inr (.inl ⟨_,_,_,_,hh',hc,hg⟩)
  exact .inr (.inl ⟨_,_,_,_,hh',hc,hc.compatible hp h₁⟩)

end Directions.BandGap.Lift.Drop.Gram.Three
