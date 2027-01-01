/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderScore
public import Atlas31.Models.AtlasAcceptance

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

/-! One verified integer for every symmetric board. The fast branch for
rational boards checks a common translation and scaling before scoring. -/

def sequence (q : Spec) : List V :=
  ⟨0,0,0,0,1⟩ :: (q.2.flatten ++ q.2.flatten.map V.neg)

theorem sequence_ok {q : Spec} (hq : q ∈ specs) :
    Enumerates (sequence q) (V.eval q.1) (Atlas.model q) := by
  constructor
  · have he : V.eval q.1 ⟨0,0,0,0,1⟩ = 0 := by
      apply Complex.ext <;> simp [V.eval]
    have ht : V.eval q.1 ∘ V.neg = Neg.neg ∘ V.eval q.1 := funext (V.neg_eval q.1)
    rw [sequence,List.map_cons,List.map_append,List.toFinset_cons,List.toFinset_append,he,
      List.map_map,ht,←List.map_map,List.toFinset_map Neg.neg]
    rfl
  rw [(specs_valid q hq).2.2]
  simp only [sequence,List.length_cons,List.length_append,List.length_map,two_mul]

abbrev Datum := Spec × ℤ × List Pair

def check (a : Datum) : Bool :=
  let S := sequence a.1
  if a.2.2.isEmpty then S.all V.good && measure S (signed a.1.1) == a.2.1
  else scaled S a.2.2 && measure a.2.2 side == a.2.1

theorem check_sound {a : Datum} (hq : a.1 ∈ specs) (hc : check a = true) :
    score (Atlas.model a.1) = a.2.1 := by
  have h := sequence_ok hq
  simp only [check] at hc
  split at hc <;> rw [Bool.and_eq_true,beq_iff_eq] at hc
  · exact (exact_score h hc.1).symm.trans hc.2
  exact (scaled_score h hc.1).symm.trans hc.2

theorem all_scores (L : List Datum) (hp : L.map Prod.fst = specs)
    (hc : L.all check = true) :
    catalogue.map score = L.map (fun a => a.2.1) := by
  rw [catalogue,←hp,List.map_map,List.map_map]
  apply List.map_congr_left
  intro a ha
  exact check_sound (by rw [←hp]; exact List.mem_map_of_mem ha) (List.all_eq_true.mp hc _ ha)

end OrderTypes

end Directions.Critical
