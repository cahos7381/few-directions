/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.TipField
/-!
# Description by a stack and a critical first layer
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Tips

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}


/-- The exceptional layer has period r and its square has exactly this period. -/
structure Patch (E : Finset ℂ) (a : ℂ) (r h : ℕ) : Prop where
  anchor : ‖a‖=1
  large : 5≤r
  pos : 0<h
  divisor : r∣h
  sub : E⊆Directions.layer h a
  period : Periodic E r
  exact : Exact (E*E) r
  balance : (E*E).card+r=2*E.card

/-- The optional tail is completely filled. The step is ignored for k=1. -/
structure Shape (X : Finset ℂ) (K : IntermediateField ℚ ℝ)
    (a g : ℂ) (r h k : ℕ) (E : Finset ℂ) : Prop where
  patch : Patch E a r h
  admissible : Admissible K h
  step : UnitStep K h g
  width : 0<k
  infinite : 2≤k → Aperiodic g
  restored : X=(stack a g h k \ Directions.layer h a) ∪ E

theorem stack_single (a g : ℂ) (h : ℕ) : stack a g h 1=Directions.layer h a := by
  ext z
  rw [mem_stack]
  simp

theorem Solid.shape (o : Solid X K r) :
    ∃ a g h k E, Shape X K a g r h k E := by
  by_cases hc : 2≤Corona.classes X
  · obtain ⟨a,g,h,c⟩ := (product_classification X _).mp ⟨o.unit,rfl,hc,o.small⟩
    exact ⟨a,g,h,_,tip X a h,
      ⟨c.frame.anchor,o.large,c.frame.pos,o.tip_divisor c,inter_subset_right,o.tip_periodic c,
       o.tip_exact c,o.tip_balance c⟩,
      o.cut_admissible c,o.cut_step c,by omega,fun _ => c.frame.infinite,o.restored c⟩
  obtain ⟨h,a,hd,hm,ha,hs⟩ := o.pure (by omega)
  obtain ⟨g,hg⟩ := step_exists hm
  exact ⟨a,g,h,1,X,⟨ha,o.large,by have := hm.1;omega,hd,hs,o.period,o.exact,o.balance⟩,
    hm,hg,by decide,by omega,by simp [stack_single]⟩

namespace Patch

variable (p : Patch E a r h)
include p

theorem positive : 0<r := by have := p.large;omega

theorem unit : UnitSet E := fun _ hx => layer_unit p.pos p.anchor (p.sub hx)

theorem nonempty : E.Nonempty := card_pos.mp (by have := p.large;have := p.balance;omega)

theorem square_unit : UnitSet (E*E) := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  rw [norm_mul,p.unit _ hx,p.unit _ hy,one_mul]

theorem bounded : E.card≤h := (card_le_card p.sub).trans
  (card_layer p.pos (unit_ne p.anchor)).le

theorem divides : r≤h := Nat.le_of_dvd p.pos p.divisor

end Patch

namespace Shape

variable (o : Shape X K a g r h k E)
include o

theorem frame (hw : 2≤k) : Corona.Frame a g h k :=
  ⟨o.patch.anchor,o.step.unit,o.infinite hw,o.patch.pos,hw⟩

theorem first : Directions.layer h a⊆stack a g h k := by
  intro z hz
  exact mem_stack.mpr ⟨0,o.width,by simpa using hz⟩

theorem sub : X⊆stack a g h k := by
  rw [o.restored]
  exact union_subset sdiff_subset (o.patch.sub.trans o.first)

theorem layer : tip X a h = E := by
  rw [o.restored]
  ext z
  simp only [tip,mem_inter,mem_union,mem_sdiff]
  have := @o.patch.sub z
  tauto

theorem zero : Corona.loss X a g h k = 0 := by
  unfold Corona.loss
  rw [o.restored,sdiff_eq_empty_iff_subset.mpr subset_union_left,card_empty]

theorem cut (hw : 2≤k) : Corona.Cut X a g h k :=
  ⟨o.frame hw,o.sub,by rw [o.layer,o.zero];have := o.patch.balance;have := o.patch.large;omega⟩

theorem single (hw : k=1) : X=E := by simpa [hw,stack_single] using o.restored

theorem point_count : X.card=(k-1)*h+E.card := by
  by_cases hw : 2≤k
  · simpa only [o.zero,o.layer,add_zero] using (o.cut hw).point_count
  have hk : k=1 := by have := o.width;omega
  simp [o.single hk,hk]

theorem balance : (X*X).card+r=2*X.card := by
  by_cases hw : 2≤k
  · rw [(o.cut hw).product_count,o.layer,o.point_count,show 2*k-2=2*(k-1) by omega,mul_assoc]
    have := o.patch.balance
    omega
  rw [o.single (by have := o.width;omega)]
  exact o.patch.balance

theorem unit : UnitSet X := by
  by_cases hw : 2≤k
  · exact (o.cut hw).unit
  rw [o.single (by have := o.width;omega)]
  exact o.patch.unit

theorem periodic : Periodic X r := by
  rw [o.restored]
  intro w hw z hz
  rcases mem_union.mp hz with ht|ht
  · exact mem_union_left _ (rotate_tail o.patch.pos (unit_ne o.patch.anchor) (unit_ne o.step.unit)
      (power_one_of_dvd o.patch.divisor ((mem_roots o.patch.positive).mp hw)) ht)
  exact mem_union_right _ (o.patch.period _ hw _ ht)

end Shape

end Directions.BandGap.Lift.Drop.Tips
