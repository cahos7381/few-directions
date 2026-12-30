/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapOrderedRecords
public import Lift30.Incidence.CapObservationBoth

/-!
# A common conic in a linearly labelled ordered rectangle
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift



def crossFactor (B D : ℕ) := CapSample.factor (OrderedCross.budget B D)

theorem crossFactor_pos (B D : ℕ) : 0 < crossFactor B D :=
  CapSample.factor_pos (OrderedCross.budget_pos B D)

def crossThreshold (B D : ℕ) :=
  OrderedCross.len B + CapSample.traceThreshold B (OrderedCross.budget B D)

theorem crossThreshold_pos (B D : ℕ) : 0 < crossThreshold B D :=
  Nat.add_pos_left (OrderedCross.len_pos B) _

namespace OrderedCross

variable {A Y : Finset ℂ} {B D r i j : ℕ} {t : ℂ → ℂ → ℕ}
    {f : ℕ → ℂ} {x y : ℂ} {k : ℕ → ℕ}

theorem full (h : OrderedCross A Y B D r t f) (hr : crossThreshold B D ≤ r) :
    ∃ X, Observers.Full (A ∪ Y) X ∧ General X ∧
      r ≤ crossFactor B D*(A ∩ X).card ∧ r ≤ 2*budget B D*(Y ∩ X).card := by
  obtain ⟨k,g⟩ := h.blocks
  have hl : len B ≤ r := (Nat.le_add_right _ _).trans hr
  have he : CapSample.traceThreshold B (budget B D) ≤ r := (Nat.le_add_left _ _).trans hr
  have hp := budget_pos B D
  have hn : (A ∪ Y).card ≤ budget B D*r := by
    rw [card_union_of_disjoint h.disjoint,h.left,h.right,← two_mul]
    exact Nat.mul_le_mul_right _ hp
  have hi : (range (count B r)).card ≤ budget B D*r := by
    rw [card_range]
    exact (count_le _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  exact (h.sample g).both hp he hn hi (h.records g) subset_union_left h.left
    (fun _ ha => h.first_mem ha) (fun _ hx => h.watch_many g hl hx)

theorem conic (h : OrderedCross A Y B D r t f) (hr : crossThreshold B D ≤ r) :
    ∃ X ⊆ A ∪ Y, General X ∧ OnConic X ∧
      r ≤ crossFactor B D*(A ∩ X).card ∧ r ≤ crossFactor B D*(Y ∩ X).card := by
  obtain ⟨X,hx,hg,ha,hy⟩ := h.full hr
  exact ⟨X,hx.sub,hg,hx.conic,ha,hy.trans (Nat.mul_le_mul_right _ CapSample.factor_le)⟩

end OrderedCross

end Directions.BandGap.Lift

