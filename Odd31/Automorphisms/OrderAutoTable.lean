/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Automorphisms.OrderAutoCertificate
public import Odd31.Order.OrderData

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace Symmetry

open Atlas Directions.Critical.System OrderTypes

/-! Aggregate the exact tests for the symmetric representatives. -/

def stats (P : Finset ℂ) : ℕ × ℕ := (count P 1,count P (-1))

structure Results (L : List (Finset ℂ)) (S : List (ℕ × ℕ)) : Prop where
  rigid : ∀ P ∈ L, Rigid P
  numbers : L.map stats = S

theorem Profile.stats_eq {P : Finset ℂ} {r s : ℕ} (h : Profile P r s) :
    stats P = (r,s) := Prod.ext h.rotations h.reflections

theorem Results.append {L T : List (Finset ℂ)} {A B : List (ℕ × ℕ)}
    (h : Results L A) (j : Results T B) : Results (L ++ T) (A ++ B) := by
  refine ⟨?_,by rw [List.map_append,h.numbers,j.numbers]⟩
  intro P hp
  exact (List.mem_append.mp hp).elim (h.rigid P) (j.rigid P)

abbrev Sheet := Spec × Guide × ℕ × ℕ

def check (s : Sheet) := certify (OrderTypes.sequence s.1) s.1.1 s.2.1 s.2.2.1 s.2.2.2

theorem check_sound {s : Sheet} (hs : s.1 ∈ specs) (hc : check s = true) :
    Profile (Atlas.model s.1) s.2.2.1 s.2.2.2 :=
  certified (specs_valid _ hs).1 (balanced_doubled _) (sequence_ok hs) hc

theorem all_checked (L : List Sheet) (hl : L.map Prod.fst=specs)
    (hc : L.all check = true) : Results catalogue (L.map (fun s => s.2.2)) := by
  have hh (s : Sheet) (hs : s ∈ L) :=
    check_sound (s:=s) (by rw [←hl]; exact List.mem_map_of_mem hs) (List.all_eq_true.mp hc _ hs)
  rw [catalogue,←hl,List.map_map]
  constructor
  · intro P hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
    exact (hh _ hs).rigid
  rw [List.map_map]
  exact List.map_congr_left (fun s hs => (hh s hs).stats_eq)

end Symmetry

end Directions.Critical
