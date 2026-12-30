module

public import Lift30.Background.Supports.TripodScore

/-!
# Three sharp obstructions at the upper edge
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Three

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Flank
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
theorem paid {P : Prop} : penalty P=0 ∧ P ∨ penalty P=1 ∧ ¬P := by
  unfold penalty
  split <;> tauto

theorem hit_zero (h : defect N t a b c=0) :
    2*t-2≤a ∧ a+t≤b ∧ b+t≤c ∧ c+t≤N+1 ∧
    First N t a b c ∧ Second N t a c ∧ Third N t a b c := by
  unfold defect overlap at h
  have h₁ := paid (P:=First N t a b c)
  have h₂ := paid (P:=Second N t a c)
  have h₃ := paid (P:=Third N t a b c)
  rcases h₁ with ⟨hp,h₁⟩|⟨hp,h₁⟩ <;> try omega
  rcases h₂ with ⟨hq,h₂⟩|⟨hq,h₂⟩ <;> try omega
  rcases h₃ with ⟨hr,h₃⟩|⟨hr,h₃⟩
  · exact ⟨by omega,by omega,by omega,by omega,h₁,h₂,h₃⟩
  omega

theorem top_needed (ht : 3≤t) (h : defect N t a b c=0) : 7*t-2≤N := by
  have := hit_zero h
  unfold First Second Third at this
  omega

theorem next_needed (f : Frame N t a b c) (h : defect N t a b c=1) : 5*t+1≤N := by
  obtain ⟨ht,hN,ha,hb,hc,hn⟩ := f
  unfold defect overlap penalty at h
  split_ifs at h <;> unfold First Second Third at * <;> omega

theorem third_needed (f : Frame N t a b c) (ht : 4≤t) (h : defect N t a b c=2) :
    N≠5*t-2 := by
  rintro rfl
  obtain ⟨_,hN,ha,hb,hc,hn⟩ := f
  unfold defect overlap penalty at h
  split_ifs at h <;> unfold First Second Third at * <;> omega

end Turn.Three

end Directions
