/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Fields.ArithmeticFields

/-!
# If there is a middle fibre, all three fibres have one class modulo the period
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



structure Middle (P A M B : Finset ℂ) (α β : ℝ) (h : ℕ) : Prop
    extends RichRows P A M B α β h where
  nonempty : M.Nonempty
  size : 500≤P.card
  count : (codes P).card≤2*P.card
  orbitA : InOrbit A h
  orbitM : InOrbit M h
  orbitB : InOrbit B h

theorem RichRows.middle (o : RichRows P A M B α β h)
    (hM : M.Nonempty) (hn : 500≤P.card) (hm : (codes P).card≤2*P.card) :
    Middle P A M B α β h := by
  have := o.base
  obtain ⟨ha,hb⟩ := o.cross hM
  obtain ⟨h₁,h₂⟩ := o.cross_le
  have := o.largeA
  have := o.largeB
  have ha' : InOrbit A h := by
    by_contra hd
    have := o.heavyA.twice o.unA o.pos hd
    omega
  have hb' : InOrbit B h := by
    by_contra hd
    have := o.heavyB.twice o.unB o.pos hd
    omega
  refine ⟨o,hM,hn,hm,ha',?_,hb'⟩
  by_contra hd
  have hh : 2*A.card≤(A*M).card := by
    by_contra! h
    exact hd (ha'.spread o.unA o.unM h)
  have hh' : 2*B.card≤(B*M).card := by
    by_contra! h
    exact hd (hb'.spread o.unB o.unM h)
  omega

namespace Middle
variable (o : Middle P A M B α β h)
include o

theorem sum_bound : 5*(A.card+B.card)≤4*P.card+4 := by
  have := o.base
  obtain ⟨ha,hb⟩ := o.cross o.nonempty
  obtain ⟨h₁,h₂⟩ := o.cross_le
  have := o.count
  omega

theorem period_bound : 100*h≤51*P.card := by
  have h₁ := o.energy
  have h₂ := o.sum_bound
  have h₃ := o.size
  have hh := Nat.mul_le_mul h₂ h₂
  by_contra! hc
  have hd := Nat.mul_le_mul_right P.card hc.le
  nlinarith [sq_nonneg ((A.card:ℤ)-B.card),sq_nonneg ((P.card:ℤ)-500)]

theorem dense :
    h+2<2*A.card ∧ h+2<2*B.card ∧ h<A.card+M.card ∧ h<M.card+B.card ∧ h<A.card+B.card := by
  have := o.period_bound
  have := o.size
  have := o.largeA
  have := o.largeB
  have := o.card
  have := o.sum_bound
  omega

end Middle

end Directions.BandGap.Lift.Drop.Gram.Window
