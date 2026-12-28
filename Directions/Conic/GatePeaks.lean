module

public import Directions.Conic.GateCounts

/-!
# The endpoints of every tight pair lie in a constant list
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


def Full (A : Finset ℂ) (s : ℂ) := s∈products A ∧ tally A s=A.card

def Peak (A : Finset ℂ) (s : ℂ) := s∈products A ∧ tally A s+1=A.card

def Next (A : Finset ℂ) (s : ℂ) := s∈products A ∧ tally A s+2=A.card

def Near (B : Finset ℂ) (s t : ℂ) := s≠t ∧ Facing B s t

theorem Certificate.pair : Certificate A 2 ↔
    ∃ s t, Near (products A) s t ∧
      ((Full A s ∧ Next A t) ∨ (Next A s ∧ Full A t) ∨ (Peak A s ∧ Peak A t)) := by
  unfold Certificate Near Full Next Peak
  constructor
  · rintro ⟨s,hs,t,ht,h,hf,he⟩
    have hu : tally A s≤A.card := card_filter_le ..
    have hv : tally A t≤A.card := card_filter_le ..
    refine ⟨s,t,⟨h,hf⟩,?_⟩
    by_cases hx : tally A s=A.card
    · exact .inl ⟨⟨hs,hx⟩,ht,by omega⟩
    by_cases hy : tally A t=A.card
    · exact .inr (.inl ⟨⟨hs,by omega⟩,ht,hy⟩)
    exact .inr (.inr ⟨⟨hs,by omega⟩,ht,by omega⟩)
  rintro ⟨s,t,⟨h,hf⟩,hh⟩
  rcases hh with ⟨⟨hs,h₁⟩,ht,h₂⟩|⟨⟨hs,h₁⟩,ht,h₂⟩|⟨⟨hs,h₁⟩,ht,h₂⟩ <;>
    exact ⟨s,hs,t,ht,h,hf,by omega⟩

theorem teeth_full (hn : 5≤n) : teeth n r=n ↔ n%2=0 ∧ r=n-1 := by
  unfold teeth width
  split <;> omega

theorem teeth_peak (hn : 5≤n) :
    teeth n r+1=n ↔ n%2=1 ∧ (r=n-2 ∨ r=n-1 ∨ r=n) := by
  unfold teeth width
  split <;> omega

theorem teeth_next (hn : 5≤n) :
    teeth n r+2=n ↔ n%2=0 ∧ (r=n-3 ∨ r=n-2 ∨ r=n ∨ r=n+1) := by
  unfold teeth width
  split <;> omega

end Turn.Shapes

end Directions
