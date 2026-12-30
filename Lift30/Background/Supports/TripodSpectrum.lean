module

public import Lift30.Background.Supports.TripodExtract

/-!
# An exact test at every order with three vertices left free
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
def Fits (N t m : ℕ) := m≤N ∧
  (m≤5*t-3 ∨
    m=5*t-2 ∧ (t=3 ∨ 5*t-1≤N) ∨
    m=5*t-1 ∧ 5*t+1≤N ∨
    m=5*t ∧ 7*t-2≤N)

theorem necessary (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) (hl : 2*t+3≤m)
    (h : Run.Has g N (t+3) m t) : Fits N t m := by
  have hm := (host_bound hp h).2
  obtain ⟨S,hs,ha,hc,hv⟩ := h
  obtain ⟨a,b,c,hf,rfl⟩ := extract ht (by omega) hg hs ha hc
  have he := hf.score hg
  rw [hv] at he
  have h₀ := top_needed (N:=N) (a:=a) (b:=b) (c:=c) ht
  have h₁ := next_needed hf
  have h₂ := third_needed hf
  unfold Fits
  omega

theorem sufficient (ht : 3≤t) (hg : IsPrimitiveRoot g N) (hl : 2*t+3≤m)
    (h : Fits N t m) : Run.Has g N (t+3) m t := by
  rcases h with ⟨hm,h|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩⟩
  · exact bridge_all ht hl h hm hg
  · by_cases hv : 5*t-1≤N
    · exact build_third ht hv hg
    rw [show t=3 by omega,show N=13 by omega]
    rw [show N=13 by omega] at hg
    exact build_small hg
  · exact build_next ht h hg
  exact build_top ht h hg

theorem three_iff (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) (hl : 2*t+3≤m) :
    Run.Has g N (t+3) m t ↔ Fits N t m :=
  ⟨necessary ht hp hg hl,sufficient ht hg hl⟩

theorem threshold (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    Run.Has g N (t+3) (5*t) t ↔ 7*t-2≤N := by
  rw [three_iff ht hp hg (by omega),Fits]
  omega

end Turn.Three

end Directions
