/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemAudit
public import Atlas31.Models.AtlasAcceptance

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Which of the 110 symmetric representatives have a complete system. -/

namespace Atlas

open Directions.Critical.System

/-- Zero-based indices in the order of `Atlas.specs`. -/
def rejected : List ℕ := [13,23,41,89]

private theorem plans_length : plans.length = 110 := rfl

private theorem verdicts :
    plans.map Plan.verdict = (List.range 110).map (fun i => !(rejected.contains i)) :=
  by decide +kernel

theorem systems (i : ℕ) (h : i < specs.length) :
    HasCompleteSystem (model specs[i]) ↔ i ∉ rejected := by
  have hh : i < 110 := h.trans_eq specs_length
  have hp : i < plans.length := hh.trans_eq plans_length.symm
  have ht : i < (specs.zip plans).length := by rw [List.length_zip];exact lt_min h hp
  have hc := List.all_eq_true.mp verified _ (List.getElem_mem ht)
  rw [List.getElem_zip] at hc
  obtain ⟨ha,_,hb⟩ := specs_valid _ (List.getElem_mem h)
  have hv := congrArg (fun l : List Bool => l[i]?) verdicts
  simp only [List.getElem?_map,List.getElem?_eq_getElem hp,List.getElem?_range hh,
    Option.map_some,Option.some.injEq] at hv
  rw [System.classification (p:=plans[i]'hp) (q:=specs[i]'h) hc ha hb,hv]
  simp only [Bool.not_eq_true',←Bool.not_eq_true,List.contains_iff_mem]

theorem catalogue_systems (i : ℕ) (h : i < catalogue.length) :
    HasCompleteSystem catalogue[i] ↔ i ∉ rejected := by
  unfold catalogue at h ⊢
  rw [List.getElem_map]
  exact systems _ _

end Atlas


end Directions.Critical
