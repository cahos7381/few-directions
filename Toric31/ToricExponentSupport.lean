/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TVSupports

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Volume

open Label Module
open scoped Pointwise Topology

open Spike
variable {d n m N : ℕ} {B : Finset (Grid d)} {i : Fin d} {x y : Grid d}

theorem attain (hd : 0<d) (h : (N=1 ∧ m=d+1) ∨ (d+2≤m ∧ m≤d+N)) :
    ∃ B : Finset (Grid d), standard d ⊆ B ∧ B.card=m ∧
      Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d) atTop (𝓝 ((N:ℝ)/d.factorial)) := by
  rcases h with ⟨rfl,rfl⟩ | ⟨hl,hu⟩
  · have hb : (standard d).card=d+1 := by
      simpa only [one_smul,show 1+d=d+1 by omega,Nat.choose_succ_self_right] using
        Spike.count 1 d
    refine ⟨standard d,Subset.refl _,hb,?_⟩
    simpa using minimal_growth zero (std_generates (Subset.refl _)) hb
  obtain ⟨B,hs,ha,hb⟩ := supports ⟨0,hd⟩ hl hu
  exact ⟨B,fun _ hx => hs (mem_insert_of_mem hx),hb,spike_growth_general (by omega) hs ha⟩

/-- All possible sizes of a generating exponent set of prescribed normalized volume. -/
theorem support_iff (hd : 0<d) :
    (∃ B : Finset (Grid d), 0∈B ∧ AddSubgroup.closure (B : Set (Grid d)) = ⊤ ∧
      B.card=m ∧ Tendsto (fun n : ℕ => ((n • B).card:ℝ)/(n:ℝ)^d)
        atTop (𝓝 ((N:ℝ)/d.factorial))) ↔
    (N=1 ∧ m=d+1) ∨ (d+2≤m ∧ m≤d+N) := by
  constructor
  · rintro ⟨B,h₀,hg,rfl,ht⟩
    exact possible h₀ hg ht
  intro h
  obtain ⟨B,hs,hb,ht⟩ := attain hd h
  exact ⟨B,hs zero,std_generates hs,hb,ht⟩

end Toric.Volume

end ComplexGap


end Directions.Critical
