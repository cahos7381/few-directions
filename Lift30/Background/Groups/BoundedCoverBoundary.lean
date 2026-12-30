module

public import Lift30.Background.Results.JamisonStretch

/-!
# Numerical room at a complete restricted product boundary
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
structure Full (A : Finset G) (k : ℕ) : Prop where
  large : 6≤A.card
  sub : A⊆restricted A
  group : IsFiniteSubgroup (restricted A)
  quota : (torsion A).card≤k
  parity : k=1 ∨ k=2

structure Critical (A : Finset G) (k : ℕ) : Prop extends Full A k where
  size : A.card=2*lost A+2+k

variable (f : Full A k)
include f

theorem Full.ne : A.Nonempty := card_pos.mp (by have := f.large;omega)

theorem Full.quot : (A/A).card≤(restricted A).card := by
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hz
  exact f.group.div_mem (f.sub hx) (f.sub hy)

theorem Full.labels : A*A=restricted A := by
  apply Subset.antisymm _ (restricted_subset _)
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  exact f.group.mul_mem (f.sub hx) (f.sub hy)

omit f in
theorem budget (A : Finset G) : 2*(restricted A).card+2*lost A+A.card=A.card^2 := by
  rw [←mul_add,loss_spec,twice_pairs]

theorem Full.limit : A.card≤2*lost A+2+k := by
  have hn := f.large
  have hk := f.parity
  have h := budget A
  have hb := bound f.ne f.quota
  have hu := f.quot
  by_contra! hi
  have ht : A.card≤2*lost A+4+k := by
    by_contra! hg
    have hh := Nat.mul_self_le_mul_self (show 2*lost A+5+k≤A.card by omega)
    have hw := Nat.mul_le_mul_left (2*lost A+5+k) (show 2*lost A+5+k≤A.card by omega)
    rcases hk with rfl|rfl <;> nlinarith
  have hh := narrow f.ne f.quota hu ht
  have hw := Nat.mul_le_mul_left A.card (show 2*lost A+3+k≤A.card by omega)
  rcases hk with rfl|rfl <;> nlinarith

omit f

theorem Critical.margin (b : Critical A k) :
    (restricted A).card+k+3*A.card+2*lost A*(lost A+k+1)=
      A.card^2+2+(2*lost A+2) := by
  have := budget A
  have h := b.size
  rcases b.parity with rfl|rfl <;> nlinarith [congrArg (·^2) h]

end Pressure.Cover

end Directions
