/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderClassify

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace OrderTypes

open Atlas

namespace Census

/-! The finite contribution to each count, using only the sizes and the
already verified side-count scores. -/

open ShortAsym

def sizes : List ℕ := [
  9,11,11,11,11,11,11,11,13,13,13,13,13,15,15,15,15,15,15,15,
  15,17,17,17,17,17,17,17,17,17,17,17,19,19,19,21,21,21,21,21,
  21,23,23,23,23,23,23,23,25,25,25,25,27,29,29,29,29,31,33,35,
  35,37,45,47,49,9,11,11,11,11,11,11,11,11,11,13,13,13,13,13,
  13,13,13,13,13,15,15,15,15,17,17,9,9,11,13,13,15,17,13,17,
  13,17,13,15,17,19,15,17,17,31,7,7,9,11,13,13,13]

theorem sizes_ok : sporadics.map Finset.card = sizes := by
  have hs : catalogue.map Finset.card = specs.map (fun q => (sequence q).length) := by
    rw [catalogue,List.map_map]
    exact List.map_congr_left (fun q hq => (sequence_ok hq).card.symm)
  rw [sporadics,List.map_append,hs]
  simp only [asymmetric,List.map_cons,List.map_nil,←asym1_ok.card,←asym2_ok.card,
    ←asym3_ok.card,←asym4_ok.card,←asym5_ok.card,cubic.2.2.card,←asym7_ok.card]
  rfl

def stat (P : Finset ℂ) := (P.card,score P)
def stats := sizes.zip (tags ++ tailTags)

theorem stats_ok : sporadics.map stat = stats := by
  have hs : sporadics.map score = tags ++ tailTags := by
    rw [sporadics,List.map_append,catalogue_scores,asymmetric_scores]
  rw [stats,←sizes_ok,←hs,List.zip_map']
  rfl

def slice (N : ℕ) := stats.filter fun p => p.1 == 2*N+1
def chosen (N : ℕ) := sporadics.filter fun P => P.card == 2*N+1

theorem slice_eq (N : ℕ) : slice N = (chosen N).map stat := by
  rw [slice,←stats_ok,List.filter_map]
  rfl

def census (full : Bool) : List ℕ :=
  if full then [0,0,0,2,5,18,23,15,19,4,6,7,4,1,4,2,1,2,1,0,0,0,1,1,1]
  else [0,0,0,2,3,14,21,15,19,4,6,7,4,1,4,2,1,2,1,0,0,0,1,1,1]

def extraCount (full : Bool) (N : ℕ) := (census full).getD N 0

def tally (full : Bool) (N : ℕ) :=
  if full then (slice N).length else ((slice N).map Prod.snd).toFinset.card

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

theorem small_tally : ((List.range 25).all fun N =>
    tally false N == extraCount false N && tally true N == extraCount true N) = true :=
  by decide +kernel

theorem size_max : (stats.all fun p => decide (p.1 ≤ 49)) = true := by decide +kernel

theorem extra_zero {N : ℕ} (full : Bool) (h : 25≤N) : extraCount full N = 0 := by
  have hh : (census full).length ≤ N := by
    rw [show (census full).length = 25 from by cases full <;> rfl]
    exact h
  rw [extraCount,List.getD_eq_getElem?_getD,List.getElem?_eq_none hh]
  rfl

theorem tally_eq (full : Bool) (N : ℕ) : tally full N = extraCount full N := by
  by_cases h : N<25
  · have hh := List.all_eq_true.mp small_tally N (List.mem_range.mpr h)
    rw [Bool.and_eq_true,beq_iff_eq,beq_iff_eq] at hh
    cases full
    · exact hh.1
    exact hh.2
  have hn : 25≤N := not_lt.mp h
  have he : slice N = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    obtain ⟨hp,hp'⟩ := List.mem_filter.mp hp
    have hm := List.all_eq_true.mp size_max p hp
    rw [decide_eq_true_eq] at hm
    rw [beq_iff_eq] at hp'
    omega
  rw [extra_zero full hn,tally,he]
  cases full <;> simp

end Census

end OrderTypes

end Directions.Critical
