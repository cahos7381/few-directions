/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedTree20
public import Critical31.Graph.CriticalMixedTree21
public import Critical31.Graph.CriticalMixedTree22
public import Critical31.Graph.CriticalMixedTree23
public import Critical31.Graph.CriticalMixedTree24
public import Critical31.Graph.CriticalMixedTree30
public import Critical31.Graph.CriticalMixedTree31
public import Critical31.Graph.CriticalMixedTree32
public import Critical31.Graph.CriticalMixedTree33
public import Critical31.Graph.CriticalMixedTree34

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The two first-spoke choices both enter the finite graph at weight 24. -/

open IndexedSpokes.RatWindow

namespace MixCert

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

def first2 : List V := [⟨-2,1,1⟩,⟨-3,1,2⟩,⟨-4,1,3⟩,⟨-2,1,2⟩,⟨-1,1,1⟩]

theorem first2_checked : check [2,1,1] (start 2) false first2 (.use .pair []) = true := by
  decide +kernel

theorem short2_checked (hp : p ∈ first2) :
    ∃ t : Tree, verify graph true 21 [2,1,1] (firstStep 2 p) t = true := by
  simp only [first2,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,tree20_checked⟩
  · exact ⟨_,tree21_checked⟩
  · exact ⟨_,tree22_checked⟩
  · exact ⟨_,tree23_checked⟩
  · exact ⟨_,tree24_checked⟩

def first3 : List V := [⟨-3,2,1⟩,⟨-2,1,1⟩,⟨-3,1,2⟩,⟨-3,2,3⟩,⟨-1,2,1⟩]

theorem first3_checked : check [2,1,1] (start 3) false first3 (.use .pair []) = true := by
  decide +kernel

theorem short3_checked (hp : p ∈ first3) :
    ∃ t : Tree, verify graph true 21 [2,1,1] (firstStep 3 p) t = true := by
  simp only [first3,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,tree30_checked⟩
  · exact ⟨_,tree31_checked⟩
  · exact ⟨_,tree32_checked⟩
  · exact ⟨_,tree33_checked⟩
  · exact ⟨_,tree34_checked⟩

theorem seed (H : MixedWindow m w false) (h₀ : n m 0=2) (h₁ : n m 1=1)
    (hx : (w 0 1).re=2 ∨ (w 0 1).re=3) (hw : m.sum=24) :
    ∃ r z, State graph (m.drop 1) (mixedShift w 1) r z := by
  have hl := has_third H (by omega) h₁ (by omega)
  have ha : Active [2,1,1] m := ⟨first_prefix H h₀.ge h₁ hl,h₀.symm⟩
  have ht : Weight true m := hw
  rcases hx with h|h
  · obtain ⟨p,hp,F⟩ := first_sound H h₀.ge h₁ hl (lam:=2) (by simpa) first2_checked
    obtain ⟨t,hv⟩ := short2_checked hp
    exact verify_sound H ht ha F hv
  obtain ⟨p,hp,F⟩ := first_sound H h₀.ge h₁ hl (lam:=3) (by simpa) first3_checked
  obtain ⟨t,hv⟩ := short3_checked hp
  exact verify_sound H ht ha F hv

end MixCert

end Directions.Critical
