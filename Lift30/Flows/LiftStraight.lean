/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.LiftReturns

/-!
# Affine rigidity for recurrent heights on a realized row
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Incidence

open MeasureTheory Topology Function Rank
open Directions.LatticeGap

variable {v u τ z c : ℤ → ℝ} {g : Tail.Grid ℤ} {δ : ℝ}
  {n m N B C H : ℕ} {i j a b d e : ℤ} {Q F : ℤ → ℂ}


theorem Row.straight (h : Row g v u τ z c) (hr : Returns (marks v z)) : Straight v z := by
  by_contra hn
  obtain ⟨a,b,d,e,hf⟩ := find_fan h.pre.inj hn
  obtain ⟨δ,hδ,X,hx,U,hu,Y,hy,Z,hz,hs⟩ := hf.neighborhoods
  obtain ⟨k₁,h₁⟩ := many hr hx
  obtain ⟨k₂,h₂⟩ := many hr hu
  obtain ⟨k₃,h₃⟩ := many hr hy
  obtain ⟨k₄,h₄⟩ := many hr hz
  let A := 1+k₁+k₂+k₃+k₄
  have ha : 0 < A := by unfold A;omega
  obtain ⟨m,he,hx',hu',hy',hz'⟩ := ((h.no_stars hδ ha).and
    ((h₁ A ha (by unfold A;omega)).and ((h₂ A ha (by unfold A;omega)).and
    ((h₃ A ha (by unfold A;omega)).and (h₄ A ha (by unfold A;omega)))))).exists
  apply he
  refine ⟨_,_,_,_,hx',hu',hy',hz',?_⟩
  intro i hi j hj k hk l hl
  exact hs _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 _ (mem_filter.mp hk).2 _
    (mem_filter.mp hl).2

end Directions.BandGap.Lift.Incidence
