/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticHeavy

/-!
# Two endpoint sets with a shared period
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise

namespace Directions.BandGap.Lift.Drop.Gram.Window

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {F T : PlaneMap} {w x y z g a : ℂ} {u : ℝ}

variable {Q R : Finset ℂ} {c b : ℂ} {k j l : ℕ}

variable {X Y E : Finset ℂ} {i h : ℕ}

variable {A B : Finset ℂ}

open Turn.Shapes Three

variable {α β γ δ : ℝ} {M L H J : Finset ℂ}
variable {S T₀ : Finset ℝ} {f : ℝ → ℂ} {d₀ : Bool}
local notation "φ" => Corona.phase



structure RichRows (P A M B : Finset ℂ) (α β : ℝ) (h : ℕ) : Prop
    extends Rows P A M B α β where
  rich : Rich P.card (inverse A) B
  period : EndPeriod (inverse A) B h

theorem rows_alternative (o : Rows P A M B α β)
    (hn : 500≤P.card) (hm : (codes P).card≤2*P.card+2) :
    (∃ a w h k, Packed P a w h k) ∨ ∃ h, RichRows P A M B α β h := by
  rcases small_or_rich o hn hm with e|e
  · exact .inl e
  obtain ⟨h,hp⟩ := end_period e.left e.right e.lx e.ly
  exact .inr ⟨h,o,e,hp⟩

theorem Heavy.lower (ho : Heavy n X h) (hn : X.Nonempty) : 8*n≤25*X.card := by
  obtain ⟨a,ha⟩ := hn
  exact (ho _ ha).trans (Nat.mul_le_mul_left _ (card_le_card tip_sub))

theorem Heavy.twice (ho : Heavy n X h) (hu : UnitSet X) (hh : 0<h) (hs : ¬InOrbit X h) :
    16*n≤25*X.card := by
  unfold InOrbit at hs
  push Not at hs
  obtain ⟨x,hx,y,hy,he⟩ := hs
  have h₁ := ho _ hx
  have h₂ := ho _ hy
  have ht : Disjoint (tip X x h) (tip X y h) := by
    exact disjoint_left.mpr fun _ hw hz => he
      (((in_tip hh (unit_ne (hu _ hx))).mp hw).2.symm.trans
        ((in_tip hh (unit_ne (hu _ hy))).mp hz).2)
  have := card_le_card (show tip X x h ∪ tip X y h⊆X from union_subset tip_sub tip_sub)
  rw [card_union_of_disjoint ht] at this
  omega

theorem ray_lower (hu : UnitSet X) (hn : X.Nonempty) : X.card ≤ (products X).card+1 := by
  obtain ⟨x,hx⟩ := hn
  rw [←ray_card hu hx]
  exact Nat.add_le_add_right (card_le_card (ray_sub hu hx)) _

namespace RichRows
variable (o : RichRows P A M B α β h)
include o

theorem pos : 0<h := o.period.pos

theorem heavyA : Heavy P.card A h := inverse_heavy o.unA o.pos (o.rich.heavy o.period)

theorem heavyB : Heavy P.card B h := o.rich.flip.heavy o.period.flip

theorem largeA : 8*P.card≤25*A.card := o.heavyA.lower o.left

theorem largeB : 8*P.card≤25*B.card := o.heavyB.lower o.right

theorem few : (powers A h).card+(powers B h).card≤3 := by
  have := o.rich.few o.period
  rwa [inverse_powers] at this

theorem twinA : NoTwins A h := inverse_twins (o.rich.twin_free o.period)

theorem twinB : NoTwins B h := o.rich.flip.twin_free o.period.flip

theorem bound : 32*h≤25*(A.card+B.card) := by
  have := o.rich.bound o.period
  rwa [inverse_size] at this

theorem energy : h*(8*P.card)≤25*(A.card*B.card) := by
  have := (Nat.mul_le_mul_right _ o.period.le).trans o.rich.energy
  rwa [inverse_size] at this

theorem half (ho : ¬InOrbit A h ∨ ¬InOrbit B h) : 64*h≤25*(A.card+B.card) := by
  rcases ho with ho|ho
  · have := o.rich.half o.period (fun e => ho (inverse_orbit e))
    rwa [inverse_size] at this
  have := o.rich.flip.half o.period.flip ho
  rwa [inverse_size,add_comm B.card] at this

theorem split : InOrbit A h ∨ InOrbit B h :=
  (o.rich.split o.period).imp_left inverse_orbit

theorem base : A.card+B.card+(A*M).card+(A*B).card+(B*M).card≤(codes P).card+2 := by
  have := ray_lower o.unA o.left
  have := ray_lower o.unB o.right
  have h₁ := card_le_card o.fan_sub
  rw [o.fan_card,prod_card P] at h₁
  omega

theorem cross (hn : M.Nonempty) :
    A.card≤(A*M).card ∧ B.card≤(B*M).card := by
  obtain ⟨x,hx⟩ := hn
  rw [mul_comm A M,mul_comm B M]
  exact ⟨card_left hx (unit_ne (o.unM _ hx)) _,card_left hx (unit_ne (o.unM _ hx)) _⟩

end RichRows

end Directions.BandGap.Lift.Drop.Gram.Window
