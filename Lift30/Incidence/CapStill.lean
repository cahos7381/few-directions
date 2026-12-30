/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapStillOrder
public import Lift30.Incidence.CapOrderedConic

/-!
# Common conic portions on a crossing rectangle with a stationary team
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Wiring Wiring.Sectors

variable {P A Y : Finset ℂ} {x y z u v : ℂ} {i j s B D r : ℕ} {b : Bool}

theorem still_conic (hp : Set.InjOn Complex.re ↑P) (hb : LineBound P B)
    (ha : A ⊆ P) (hy : Y ⊆ P) (hn : A.card = r) (hm : Y.card = r)
    (hs : still P Y i (i+D*r))
    (hc : ∀ x ∈ A, ∀ y ∈ Y, meeting P i (i+D*r) x y)
    (hr : crossThreshold B D ≤ r) :
    ∃ X ⊆ A ∪ Y, General X ∧ OnConic X ∧
      r ≤ crossFactor B D*(A ∩ X).card ∧ r ≤ crossFactor B D*(Y ∩ X).card := by
  obtain ⟨f,hf⟩ := StillOrder.ordered (b:=true) hp hb ha hy hn hm hs hc
  exact hf.conic hr

theorem still_conic_rev (hp : Set.InjOn Complex.re ↑P) (hb : LineBound P B)
    (ha : A ⊆ P) (hy : Y ⊆ P) (hn : A.card = r) (hm : Y.card = r)
    (hs : still P A i (i+D*r))
    (hc : ∀ x ∈ A, ∀ y ∈ Y, meeting P i (i+D*r) x y)
    (hr : crossThreshold B D ≤ r) :
    ∃ X ⊆ A ∪ Y, General X ∧ OnConic X ∧
      r ≤ crossFactor B D*(A ∩ X).card ∧ r ≤ crossFactor B D*(Y ∩ X).card := by
  have he (y) (hy' : y ∈ Y) (x) (hx : x ∈ A) : StillOrder.faces P i (i+D*r) false y x :=
    ⟨(hc x hx y hy').1,by rw [tick_symm];exact (hc x hx y hy').2⟩
  obtain ⟨f,hf⟩ := StillOrder.ordered hp hb hy ha hm hn hs he
  obtain ⟨X,hx,hg,hq,hu,hv⟩ := hf.conic hr
  exact ⟨X,by rwa [union_comm],hg,hq,hv,hu⟩

end Directions.BandGap.Lift

