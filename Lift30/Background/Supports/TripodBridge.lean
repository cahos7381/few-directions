module

public import Lift30.Background.Supports.TripodBuild

/-!
# Consecutive blocks cover the lower part of the three-free spectrum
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
theorem bridge_value (ht : 3≤t) (ha : t≤a) (hh : a≤2*t-2)
    (hN : a+3*t-1≤N) (hg : IsPrimitiveRoot g N) :
    Run.Has g N (t+3)
      (a+3*t-1+(if 2*a+2*t≤N then 1 else 0)+(if 2*a+3*t≤N then 1 else 0)) t := by
  have f : Frame N t a (a+t) (a+2*t) := by constructor <;> omega
  have hu : overlap N t a (a+t) (a+2*t)=2*t-2-a := by unfold overlap;omega
  have h₁ : ¬First N t a (a+t) (a+2*t) := by unfold First;omega
  have h₂ : Second N t a (a+2*t) ↔ 2*a+2*t≤N := by unfold Second;omega
  have h₃ : Third N t a (a+t) (a+2*t) ↔ 2*a+3*t≤N := by unfold Third;omega
  obtain ⟨hs,hv,hc⟩ := f.data hg
  refine ⟨_,hs,hv,hc,?_⟩
  have he := f.score hg
  simp only [defect,penalty,hu,h₁,h₂,h₃,ite_false] at he
  split_ifs at * <;> omega

theorem bridge_middle (ht : 3≤t) (hl : 4*t+2≤m) (hu : m≤5*t-3)
    (hN : m≤N) (hg : IsPrimitiveRoot g N) : Run.Has g N (t+3) m t := by
  by_cases h : 2*m≤N+3*t+2
  · have he := bridge_value (a:=m-1-3*t) ht (by omega) (by omega) (by omega) hg
    rw [ite_eq_left (by omega),ite_eq_left (by omega)] at he
    convert he using 1
    omega
  by_cases h' : 2*m≤N+4*t
  · have he := bridge_value (a:=m-3*t) ht (by omega) (by omega) (by omega) hg
    rw [ite_eq_left (by omega),ite_eq_right (by omega)] at he
    convert he using 1
    omega
  have he := bridge_value (a:=m+1-3*t) ht (by omega) (by omega) (by omega) hg
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at he
  convert he using 1
  omega

theorem bridge_all (ht : 3≤t) (hl : 2*t+3≤m) (hu : m≤5*t-3)
    (hN : m≤N) (hg : IsPrimitiveRoot g N) : Run.Has g N (t+3) m t := by
  by_cases h : 4*t+2≤m
  · exact bridge_middle ht h hu hN hg
  exact more_vertices (by omega : t≤t+1)
    (below (by omega) (by omega) (by omega) hN hg)

end Turn.Three

end Directions
