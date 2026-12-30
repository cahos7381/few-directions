module

public import Addenda.Results.JamisonTraceOrder

/-!
# Changing the index set of a marked angular type
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.SmallOrders

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging Turn.Frequency
variable {n m i j k l h N J M d b r : ℕ} {A B C : Finset ℕ} {P Q : Finset ℂ}
  {F : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {ι κ : Type} {a : ι} {c : κ} {f g : ι → ℝ} {y : κ → ℝ}
  {z w : ι → ℤ} {v : κ → ℤ} {e : ι ≃ κ}

def same (a : ι) (f : ι → ℝ) (c : κ) (y : κ → ℝ) (e : ι ≃ κ) :=
  e a=c ∧ comparisons f (y ∘ e)

theorem same.reverse (h : same a f c y e) : same c y a f e.symm := by
  refine ⟨e.symm_apply_eq.mpr h.1.symm,?_⟩
  intro i j k l t ht
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using
    (h.2 (e.symm i) (e.symm j) (e.symm k) (e.symm l) t ht).symm

theorem same.pull (h : same a f c y e) (hv : onGrid c y N v) :
    onGrid a f N (v ∘ e) := by
  refine ⟨hv.1,by rw [Function.comp_apply,h.1,hv.2.1],?_⟩
  intro i j k l t ht
  exact (h.2 i j k l t ht).trans (hv.2.2 (e i) (e j) (e k) (e l) t ht)

theorem same.sub (h : same a f c y e) :
    AngleSieve.spectrum c y⊆AngleSieve.spectrum a f := by
  rintro N ⟨v,hv,hp⟩
  refine ⟨_,h.pull hv,fun J hj => hp J ?_⟩
  intro i
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hj (e.symm i)

theorem same.eq (h : same a f c y e) :
    AngleSieve.spectrum a f=AngleSieve.spectrum c y :=
  Set.Subset.antisymm h.reverse.sub h.sub

theorem same.real (h : same a f c y e) (hy : AngleGrid.normalized c y) :
    AngleGrid.normalized a (y ∘ e) :=
  ⟨by rw [Function.comp_apply,h.1,hy.1],fun _ => hy.2 _⟩

end Turn.SmallOrders

end Directions
