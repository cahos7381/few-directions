module

public import Lift30.Background.Supports.TripodBound

/-!
# Explicit realizations at and beyond the three critical orders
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
theorem Frame.realize (f : Frame N t a b c) (hg : IsPrimitiveRoot g N)
    (he : defect N t a b c=d) :
    Run.Has g N (t+3) (5*t-d) t := by
  obtain ⟨hs,ha,hc⟩ := f.data hg
  have := f.score hg
  exact ⟨_,hs,ha,hc,by omega⟩

theorem cost (h : overlap N t a b c=i) (h₁ : First N t a b c)
    (h₂ : ¬Second N t a c) (h₃ : Third N t a b c) : defect N t a b c=i+1 := by
  simp [defect,penalty,h,h₁,h₂,h₃]

theorem build_top (ht : 3≤t) (hN : 7*t-2≤N) (hg : IsPrimitiveRoot g N) :
    Run.Has g N (t+3) (5*t) t := by
  let i := (N-(7*t-2)+1)/2
  have hi : N-(7*t-2)≤2*i ∧ 2*i≤N-(7*t-2)+1 := by unfold i;omega
  have f : Frame N t (2*t) (4*t-2+i) (5*t-2+i) := by constructor <;> omega
  have ha : First N t (2*t) (4*t-2+i) (5*t-2+i) := .inr (.inl (by omega))
  have hb : Second N t (2*t) (5*t-2+i) := .inl (by omega)
  have hc : Third N t (2*t) (4*t-2+i) (5*t-2+i) := .inr (.inl (by omega))
  have hd : overlap N t (2*t) (4*t-2+i) (5*t-2+i)=0 := by unfold overlap;omega
  exact f.realize (d:=0) hg (by simp [defect,hd,penalty,ha,hb,hc])

theorem build_next (ht : 3≤t) (hN : 5*t+1≤N) (hg : IsPrimitiveRoot g N) :
    Run.Has g N (t+3) (5*t-1) t := by
  let i := (N-(5*t+1))/2
  have hi : 2*i+5*t+1≤N ∧ N≤2*i+5*t+2 := by unfold i;omega
  have f : Frame N t (2*t+i) (3*t+i) (4*t+i) := by constructor <;> omega
  refine f.realize hg (cost (i:=0) ?_ ?_ ?_ ?_)
  · unfold overlap;omega
  · exact .inr (.inl (by omega))
  · unfold Second;omega
  exact .inr (.inl (by omega))

theorem build_third (ht : 3≤t) (hN : 5*t-1≤N) (hg : IsPrimitiveRoot g N) :
    Run.Has g N (t+3) (5*t-2) t := by
  let i := (N-(5*t-1)+1)/2
  have hi : N-(5*t-1)≤2*i ∧ 2*i≤N-(5*t-1)+1 := by unfold i;omega
  have f : Frame N t (2*t-1+i) (3*t-1+i) (4*t-2+i) := by constructor <;> omega
  refine f.realize hg (cost (i:=1) ?_ ?_ ?_ ?_)
  · unfold overlap;omega
  · exact .inr (.inl (by omega))
  · unfold Second;omega
  exact .inr (.inl (by omega))

theorem build_small (hg : IsPrimitiveRoot g 13) : Run.Has g 13 6 13 3 := by
  have f : Frame 13 3 3 6 10 := by constructor <;> decide
  exact f.realize (d:=2) hg (by norm_num [defect,overlap,penalty,First,Second,Third])

end Turn.Three

end Directions
