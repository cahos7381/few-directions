/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemObstruction
public import Atlas31.Assembly.AtlasClosed

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Symmetric boards and lists of indexed edges. -/

namespace System

open Atlas

abbrev Index := ℕ × ℕ

def origin : V := ⟨0,0,0,0,1⟩

def vectors (q : Spec) := origin :: (q.2.flatten ++ q.2.flatten.map V.neg)

def decode (S : List V) (i : Index) : Stroke := (S[i.1]?.getD origin,S[i.2]?.getD origin)

def strokes (q : Spec) (L : List Index) : List Stroke := L.map (decode (vectors q))

theorem eq_model (q : Spec) : board q.1 (vectors q) = Atlas.model q := by
  have hz : origin.eval q.1 = 0 := by apply Complex.ext <;> simp [origin,V.eval]
  unfold board vectors Atlas.model points doubled
  rw [List.map_cons,hz,List.map_append,List.map_map]
  simp only [List.toFinset_cons,List.toFinset_append,List.toFinset_map,Finset.image_image]
  congr 3
  ext x
  simp [V.neg_eval]

inductive Plan
  | yes (L : List Index)
  | no (A : List Index)
  deriving Repr

def Plan.verdict : Plan → Bool
  | .yes _ => true
  | .no _ => false

def check (q : Spec) : Plan → Bool
  | .yes L =>
    (2*q.2.flatten.length == L.length) && witness q.1 (vectors q) (strokes q L)
  | .no A => blocked q.1 (vectors q) (strokes q A)

theorem yes_of_check {q : Spec} {L : List Index}
    (h : check q (.yes L) = true) (hc : Critical (Atlas.model q))
    (hn : (Atlas.model q).card = 2*q.2.flatten.length+1) : HasCompleteSystem (Atlas.model q) := by
  rw [check,Bool.and_eq_true,beq_iff_eq] at h
  rw [←eq_model]
  apply witness_sound h.2
  rw [eq_model,strokes,List.length_map,←h.1]
  simpa only [hn,Nat.add_sub_cancel] using hc.count

theorem no_of_check {q : Spec} {A : List Index}
    (h : check q (.no A) = true) : ¬ HasCompleteSystem (Atlas.model q) := by
  rw [←eq_model]
  exact blocked_sound (A:=strokes q A) h

theorem classification {q : Spec} {p : Plan}
    (h : check q p = true) (hc : Critical (Atlas.model q))
    (hn : (Atlas.model q).card = 2*q.2.flatten.length+1) :
    HasCompleteSystem (Atlas.model q) ↔ p.verdict = true := by
  cases p with
  | yes L => exact ⟨fun _ => rfl,fun _ => yes_of_check h hc hn⟩
  | no A => exact ⟨fun hh => (no_of_check h hh).elim,fun he => by contradiction⟩

end System


end Directions.Critical
