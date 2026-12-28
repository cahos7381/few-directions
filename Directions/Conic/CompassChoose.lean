module

public import Directions.Conic.CompassNarrow

/-!
# Every possible double-arc pair uses one of the two band centers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


theorem both_center (hn : 5≤n) (hg : ‖g‖=1) (hp : p=(n+1)/2)
    (he : s≠t) (h : DoublePair n g s t) :
    Both (g^(p-1)) g s t ∨ Both (g^(p-1)) g t s := by
  have ha (x : ℂ) : Wing (g^(p-1)) g 1 x ↔ x=g^p ∨ x=g^(p-2) := by
    rw [Wing,←pow_add,←backward_pow hg (by omega),show p-1+1=p by omega,show p-1-1=p-2 by omega]
  have hb (x : ℂ) : Wing (-(g^(p-1))) g 1 x ↔ x=-g^p ∨ x=-g^(p-2) := by
    rw [Wing,neg_mul,neg_mul,←pow_add,←backward_pow hg (by omega),
      show p-1+1=p by omega,show p-1-1=p-2 by omega]
  unfold Both
  rw [ha,hb,ha,hb]
  rcases h with ⟨h₁,⟨hn',hs,ht⟩|⟨hn',hs,ht⟩⟩
  · left
    rw [show p=n/2 by omega]
    exact ⟨by rcases hs with h|⟨_,h⟩ <;> tauto,by
      rcases ht with h|h|⟨_,h⟩ <;> tauto⟩
  rw [show p-1=n/2 by omega,show p-2=n/2-1 by omega]
  by_cases h₂ : (n/2)%2=0
  · rw [h₂,Nat.add_zero] at hs ht
    rcases hs with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;>
      first | exact (he rfl).elim | exact (h₁ (neg_neg _).symm).elim | exact (h₁ rfl).elim |
        exact .inl ⟨.inr rfl,.inr (.inr rfl)⟩ | exact .inr ⟨.inr rfl,.inr (.inr rfl)⟩ |
        exact .inl ⟨.inr rfl,.inl (.inr rfl)⟩ | exact .inr ⟨.inr rfl,.inl (.inr rfl)⟩
  rw [show n/2-1+(n/2)%2=n/2 by omega] at hs ht
  rcases hs with rfl|rfl|rfl <;> rcases ht with rfl|rfl|rfl <;>
    first | exact (he rfl).elim | exact (h₁ (neg_neg _).symm).elim | exact (h₁ rfl).elim |
      exact .inl ⟨.inr rfl,.inr (.inr rfl)⟩ | exact .inr ⟨.inr rfl,.inr (.inr rfl)⟩ |
      exact .inl ⟨.inl rfl,.inr (.inr rfl)⟩ | exact .inr ⟨.inl rfl,.inr (.inr rfl)⟩

end Turn.Shapes

end Directions
