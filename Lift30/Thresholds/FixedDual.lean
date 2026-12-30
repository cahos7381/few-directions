/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.FixedUniform
/-!
# The dual minimum-degree law for every direction budget
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

variable {M : ℕ} {F : Arithmetic.Stair.Class}

/-- The budget-side predicate uses only the periodic table. -/
def MeetsBudget (n M d : ℕ) : Prop := 0<d ∧ 2*n≤M+budgetSaving d n

theorem UniformBound.meets (h : UniformBound n) (hf : InsideFrame F)
    (hc : HasBudget F n M d) : MeetsBudget n M d := by
  obtain ⟨K,hK,rfl,m,hm,hc⟩ := hc
  have hl := h _ m ⟨K,hK,le_rfl,hf hc⟩
  exact ⟨Module.finrank_pos,by omega⟩

theorem MeetsBudget.witness (h : MeetsBudget n M d) (hn : 3≤n) (hi : Includes F) :
    ∃ e≤d, HasBudget F n M e := by
  obtain ⟨m,⟨K,hK,hk,hc⟩,hm⟩ := budget_attain hn h.1
  exact ⟨_,hk,K,hK,rfl,m,by have := h.2;omega,hi hc⟩

theorem UniformBound.iff (h : UniformBound n) (hn : 3≤n)
    (hi : Includes F) (hf : InsideFrame F) :
    (∃ m≤M, HasCount F n m d) ↔ MeetsBudget n M d := by
  constructor
  · rintro ⟨m,hm,K,hK,hk,hc⟩
    have := h d m ⟨K,hK,hk,hf hc⟩
    exact ⟨lt_of_lt_of_le Module.finrank_pos hk,by omega⟩
  intro hb
  obtain ⟨_,hk,K,hK,rfl,m,hm,hc⟩ := hb.witness hn hi
  exact ⟨m,hm,K,hK,hk,hc⟩

theorem UniformBound.degree_of (h : UniformBound n) (hn : 3≤n)
    (hi : Includes F) (hf : InsideFrame F) (hm : IsLeast {d | MeetsBudget n M d} d) :
    IsLeast {e | HasBudget F n M e} d := by
  obtain ⟨e,he,hc⟩ := MeetsBudget.witness hm.1 hn hi
  have hd := hm.2 (h.meets hf hc)
  exact ⟨by rw [le_antisymm hd he];exact hc,fun _ h' => hm.2 (h.meets hf h')⟩

theorem Five.uniform_degree (h : Five) :
    ∃ N : ℕ, ∀ n M, N≤n → n≤M →
      IsLeast {d | MeetsBudget n M d} (degree n M) ∧
      IsLeast {d | HasBudget FrameCount n M d} (degree n M) ∧
      IsLeast {d | HasBudget FieldCount n M d} (degree n M) ∧
      IsLeast {d | HasBudget ConvexCount n M d} (degree n M) ∧
      IsLeast {d | HasBudget EllipseCount n M d} (degree n M) := by
  obtain ⟨N,hN⟩ := h.uniform_bound
  obtain ⟨L,hL⟩ := h.all_minimum
  refine ⟨max N (max L 3),?_⟩
  intro n M hn hM
  have hu := hN n (by omega)
  obtain ⟨hc,hf,_⟩ := hL n M (by omega) hM
  have hm : IsLeast {d | MeetsBudget n M d} (degree n M) := by
    refine ⟨hu.meets (fun {_ _ _} h => h) hf.1,?_⟩
    intro d hd
    obtain ⟨_,he,hw⟩ := MeetsBudget.witness hd (by omega) inclField
    exact (hc.2 hw).trans he
  exact ⟨hm,hf,hc,hu.degree_of (by omega) inclConvex insideConvex hm,
    hu.degree_of (by omega) (fun {_ _ _} h => h) (fun {_ _ _} h => h.field.frame) hm⟩

theorem Five.dual (h : Five) :
    ∃ N : ℕ, ∀ n M, N≤n → n≤M → ∀ d,
      degree n M≤d ↔ MeetsBudget n M d := by
  obtain ⟨N,hN⟩ := h.uniform_bound
  obtain ⟨L,hL⟩ := h.uniform_degree
  refine ⟨max N L,?_⟩
  intro n M hn hM d
  obtain ⟨hm,hf,_⟩ := hL n M (by omega) hM
  refine ⟨fun hd => ?_,fun hd => hm.2 hd⟩
  obtain ⟨K,hK,hk,m,hl,hc⟩ := hf.1
  have := hN n (by omega) d m ⟨K,hK,hk.le.trans hd,hc⟩
  exact ⟨lt_of_lt_of_le Module.finrank_pos (hk.le.trans hd),by omega⟩

end Directions.BandGap.Lift.Drop
