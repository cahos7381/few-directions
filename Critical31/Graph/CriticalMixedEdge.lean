/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedVertex

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! An actual extension follows a verified edge of the state graph. -/

open IndexedSpokes.RatWindow

namespace MixCert

variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

variable {s : Vertex} {G : List Vertex} {fresh : Bool} {r : ℕ}

def Advances (G : List Vertex) (m : List ℕ) (w : ℕ → ℕ → ℂ) (r : ℕ) (z : ℂ) :=
  ∃ k r' z', k+1 < m.length ∧ State G (m.drop k) (mixedShift w k) r' z' ∧
    (r'<r ∨ r'=r ∧ z'=IndexedSpokes.frame (w k 0) (w (k+1) 0) z)

theorem Vertex.advance (hw : s.well = true) (he : s.ok G fresh = true)
    (H : MixedWindow (grow s.shape fresh) w true) (F : Fits s.shape w s.val) :
    Advances G (grow s.shape fresh) w s.rank s.pole.eval := by
  simp only [ok,Bool.and_eq_true,List.all_eq_true] at he
  obtain ⟨p,hp,hf⟩ := check_sound H.toMixedFacts (grow_fit F fresh) he.1
  obtain ⟨e,hm,rfl⟩ := List.mem_map.mp hp
  have hh := he.2 e hm
  simp only [Edge.ok] at hh
  cases hx : G[e.dest]? with
  | none => simp [hx] at hh
  | some t =>
    have ht : t ∈ G := List.mem_of_getElem? hx
    simp only [hx,Bool.and_eq_true] at hh
    obtain ⟨hk,hs⟩ := accepts_sound ht H.toMixedFacts hf hh.1
    exact ⟨_,_,_,hk,hs,potential_sound hw H.toMixedFacts hf hk hh.2⟩

theorem State.step (hh : graphCheck G = true) (h : State G m w r z) {m' : List ℕ}
    (H : MixedWindow m' w true) (he : MixedGrow m m') : Advances G m' w r z := by
  obtain ⟨s,hs,rfl,rfl,rfl,F⟩ := h
  obtain ⟨hw,hx⟩ := graph_node hh hs
  rcases he with rfl|rfl
  · exact Vertex.advance hw (hx true) H F
  exact Vertex.advance hw (hx false) H F

def enters (G : List Vertex) (m : List ℕ) (f : ℕ → ℕ → V) (i : ℕ) : Bool :=
  match G[i]? with
  | none => false
  | some s => s.accepts m f 1

theorem enters_sound (H : MixedWindow m w full) (F : Fits m w f)
    (he : enters G m f i = true) : ∃ r z, State G (m.drop 1) (mixedShift w 1) r z := by
  cases hx : G[i]? with
  | none => simp [enters,hx] at he
  | some s =>
    have hs := List.mem_of_getElem? hx
    simp only [enters,hx] at he
    exact ⟨_,_,(Vertex.accepts_sound hs H.toMixedFacts F he).2⟩

end MixCert

end Directions.Critical
