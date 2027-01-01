/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Graph.CriticalMixedShift

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! State records and the checked transition relation for mixed windows. -/

open IndexedSpokes.RatWindow

namespace MixCert


/-- The new point, the number of discarded spokes, and the next state. -/
structure Edge where
  point : V
  cut : ℕ
  dest : ℕ

structure Exit where
  plan : Plan
  edges : List Edge

structure Vertex where
  rows : List (List V)
  rank : ℕ
  pole : V
  new : Exit
  extra : Exit

def Vertex.shape (s : Vertex) := s.rows.map List.length
def Vertex.val (s : Vertex) (i a : ℕ) : V :=
  ((s.rows[i]?.getD [])[a]?).getD ⟨0,0,0⟩

def Vertex.well (s : Vertex) : Bool :=
  let m := s.shape
  decide (22 ≤ m.sum ∧ m.sum ≤ 24 ∧ 2 ≤ m.length ∧
    0 < n m (m.length-1) ∧ s.pole.d ≠ 0) &&
  s.pole.ordered (s.val (m.length-1) 0)

def Vertex.exit (s : Vertex) (fresh : Bool) : Exit := if fresh then s.new else s.extra

def Vertex.accepts (s : Vertex) (m : List ℕ) (f : ℕ → ℕ → V) (k : ℕ) : Bool :=
  decide (k+1 < m.length) && s.shape == m.drop k && encodes s.shape (reframed f k) s.val

def Vertex.potential (s t : Vertex) (f : ℕ → ℕ → V) (k : ℕ) : Bool :=
  decide (t.rank < s.rank) ||
    (t.rank == s.rank && (reframe (f k 0) (f (k+1) 0) s.pole).matchesAt t.pole)

def Edge.ok (e : Edge) (G : List Vertex) (s : Vertex) (fresh : Bool) : Bool :=
  let m := grow s.shape fresh
  let f := finish m s.val e.point
  match G[e.dest]? with
  | none => false
  | some t => t.accepts m f e.cut && s.potential t f e.cut

def Vertex.ok (s : Vertex) (G : List Vertex) (fresh : Bool) : Bool :=
  let E := s.exit fresh
  check (grow s.shape fresh) s.val true (E.edges.map Edge.point) E.plan &&
    E.edges.all (fun e => e.ok G s fresh)

def graphCheck (G : List Vertex) : Bool :=
  G.all (fun s => s.well && s.ok G true && s.ok G false)

def State (G : List Vertex) (m : List ℕ) (w : ℕ → ℕ → ℂ) (r : ℕ) (z : ℂ) :=
  ∃ s ∈ G, m=s.shape ∧ r=s.rank ∧ z=s.pole.eval ∧ Fits m w s.val
variable {m : List ℕ} {w : ℕ → ℕ → ℂ} {f : ℕ → ℕ → V} {full : Bool}
  {i a j b k c d : ℕ} {x y z u v : ℂ} {p q : V}

variable {s t : Vertex} {G : List Vertex} {fresh : Bool} {r : ℕ}

theorem graph_node (hh : graphCheck G = true) (hs : s ∈ G) :
    s.well = true ∧ ∀ fresh : Bool, s.ok G fresh = true := by
  simp only [graphCheck,List.all_eq_true,Bool.and_eq_true] at hh
  obtain ⟨⟨hw,h₁⟩,h₂⟩ := hh s hs
  exact ⟨hw,fun fresh => by cases fresh <;> assumption⟩

theorem State.bound (hh : graphCheck G = true) (h : State G m w r z) :
    22 ≤ m.sum ∧ m.sum ≤ 24 := by
  obtain ⟨s,hs,rfl,_,_,_⟩ := h
  have hw := (graph_node hh hs).1
  simp only [Vertex.well,Bool.and_eq_true,decide_eq_true_eq] at hw
  exact ⟨hw.1.1,hw.1.2.1⟩

theorem State.pos (hh : graphCheck G = true) (h : State G m w r z) :
    0 < det z (w (m.length-1) 0) := by
  obtain ⟨s,hs,rfl,_,rfl,F⟩ := h
  have hw := (graph_node hh hs).1
  simp only [Vertex.well,Bool.and_eq_true,decide_eq_true_eq] at hw
  obtain ⟨⟨_,_,hl,hp,hd⟩,ho⟩ := hw
  exact ordered_sound (at_eval hd) (F _ _ (by omega) hp) ho

theorem Vertex.accepts_sound (hs : s ∈ G) (H : MixedFacts m w full) (F : Fits m w f)
    (hh : s.accepts m f k = true) :
    k+1 < m.length ∧ State G (m.drop k) (mixedShift w k) s.rank s.pole.eval := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
  obtain ⟨⟨hk,hm⟩,he⟩ := hh
  rw [hm] at he
  exact ⟨hk,s,hs,hm.symm,rfl,rfl,encodes_sound (shift_fits H F hk) he⟩

theorem Vertex.potential_sound (hw : s.well = true) (H : MixedFacts m w full) (F : Fits m w f)
    (hk : k+1 < m.length) (hh : s.potential t f k = true) :
    t.rank < s.rank ∨ t.rank=s.rank ∧
      t.pole.eval = IndexedSpokes.frame (w k 0) (w (k+1) 0) s.pole.eval := by
  simp only [potential,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
  rcases hh with hh|⟨hr,he⟩
  · exact Or.inl hh
  simp only [Vertex.well,Bool.and_eq_true,decide_eq_true_eq] at hw
  have hd := hw.1.2.2.2.2
  exact Or.inr ⟨hr,((shift_frame H F hk (at_eval hd)).transfer he).eval_eq⟩

end MixCert

end Directions.Critical
