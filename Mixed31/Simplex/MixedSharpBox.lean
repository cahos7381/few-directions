/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.CGWulff
public import Toric31.Growth.CGKhovCounts

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Commuting arithmetic strings with distinct lengths and possibly colliding sums. -/

namespace ComplexGap

namespace MixedSharp

open Wulff
open scoped Topology

variable {d r n b k h c m : ℕ} {q : Fin (d+1) → ℂˣ} {S : Finset Chart}
  {A B W : Finset ℂ} {x : ℂ}

open Easy

theorem variable_box {ι : Type*} (E : Finset ι) (a : ι → ℂ) (w : ι → ℕ)
    (hw : ∀ i,0<w i) :
    ∃ Y : Finset ℂ,0∈Y ∧ Y.card ≤ ∏ i∈E,w i ∧
      ∀ i∈E,w i*(Y.image (·+a i) \ Y).card ≤ Y.card := by
  let F := fun i x => x+a i
  have hc (i j) : Function.Commute (F i) (F j) := fun x => add_right_comm x _ _
  have hh : ∃ Y : Finset ℂ,0∈Y ∧ Y.card ≤ ∏ i∈E,w i ∧
      ∀ i∈E,∃ Z : Finset ℂ,Y=tube (F i) Z (w i) := by
    induction E using Finset.induction_on with
    | empty => exact ⟨{0},by simp⟩
    | @insert i E hi ih =>
      obtain ⟨Y,h₀,hY,h⟩ := ih
      refine ⟨tube (F i) Y (w i),tube_contains _ _ (hw i) h₀,?_,?_⟩
      · rw [prod_insert hi]
        exact (tube_card ..).trans (Nat.mul_le_mul_left _ hY)
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact ⟨Y,rfl⟩
      obtain ⟨Z,rfl⟩ := h j hj
      exact ⟨tube (F i) Z (w i),tube_commute (hc i j) Z (w j) (w i)⟩
  obtain ⟨Y,h₀,hY,h⟩ := hh
  refine ⟨Y,h₀,hY,fun i hi => ?_⟩
  obtain ⟨Z,rfl⟩ := h i hi
  exact tube_boundary (F i) Z (w i)

theorem multiple_step (hx : Step A h x) (m : ℕ) : Step A (m*h) (m*x) := by
  induction m with
  | zero => simpa using Step.zero A
  | succ m ih =>
    rw [Nat.succ_mul,Nat.cast_succ,add_mul,one_mul]
    exact ih.add hx

theorem digit_step (hh : 0<h) (hx : h*m*(A.image (·+x) \ A).card ≤ A.card)
    (hn : n≤m) : Step A (A.card/h) (n*x) := by
  have ht : Step A (A.image (·+x) \ A).card x := ⟨add_left_injective x,le_rfl⟩
  apply (multiple_step ht n).mono
  rw [Nat.le_div_iff_mul_le hh,mul_comm _ h,←mul_assoc]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left h hn)).trans hx

end MixedSharp

end ComplexGap

end Directions.Critical
