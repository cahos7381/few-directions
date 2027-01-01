/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedSeed
public import Critical31.Graph.CriticalMixedLongData

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A mixed-spoke graph with all local arithmetic checked by the Lean kernel. -/

open IndexedSpokes.RatWindow

namespace MixCert

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

theorem long2_checked (hp : p ∈ first2) :
    ∃ t : LongTree, longCheck (firstStep 2 p) t = true := by
  simp only [first2,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,long20_checked⟩
  · exact ⟨_,long21_checked⟩
  · exact ⟨_,long22_checked⟩
  · exact ⟨_,long23_checked⟩
  · exact ⟨_,long24_checked⟩

theorem long3_checked (hp : p ∈ first3) :
    ∃ t : LongTree, longCheck (firstStep 3 p) t = true := by
  simp only [first3,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,long30_checked⟩
  · exact ⟨_,long31_checked⟩
  · exact ⟨_,long32_checked⟩
  · exact ⟨_,long33_checked⟩
  · exact ⟨_,long34_checked⟩

theorem long (H : MixedWindow m w false) (h₀ : n m 0=4) (h₁ : n m 1=1)
    (hx : (w 0 1).re=2 ∨ (w 0 1).re=3) (hw : 7 ≤ m.sum ∧ m.sum ≤ 10) :
    ∀ i, 0 < i → i < m.length → n m i=1 ∧ (w i 0).im=1 := by
  have hl := has_third H h₀.le h₁ hw.1
  have ha := long_prefix H h₀ h₁ hl
  rcases hx with h|h
  · obtain ⟨p,hp,F⟩ := first_sound H (by omega) h₁ hl (lam:=2) (by simpa) first2_checked
    obtain ⟨t,hv⟩ := long2_checked hp
    exact long_sound H hw ha F hv
  obtain ⟨p,hp,F⟩ := first_sound H (by omega) h₁ hl (lam:=3) (by simpa) first3_checked
  obtain ⟨t,hv⟩ := long3_checked hp
  exact long_sound H hw ha F hv

end MixCert

open MixCert

/-- The explicit rational mixed-window graph, including the long-spoke branch. -/
def mixedGraph : MixedGraph where
  State := MixCert.State graph
  seed := MixCert.seed
  bound := State.bound graph_checked
  pos := State.pos graph_checked
  step := fun h H he => State.step graph_checked h H he
  long := MixCert.long

end Directions.Critical
