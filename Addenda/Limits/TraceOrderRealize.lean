module

public import Addenda.Limits.TraceOrderMarked

/-!
# Every primitive grid lifts to a copy preserving the entire labelled sweep
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Frequency

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
  {n m i j k l h N J M : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {R : Finset ℂ → Prop} {ι : Type} {a : ι} {f : ι → ℝ}

def stable (R : Finset ℂ → Prop) :=
  ∀ ⦃P U D⦄,R P → Copy.Trace P U D → OnEllipse (P.image U) → R (P.image U)

def orders (n : ℕ) (R : Finset ℂ → Prop) :=
  {N | ∃ P,P.card=n ∧ OnEllipse P ∧ Set.InjOn Complex.re (P : Set ℂ) ∧ R P ∧ ExactOrder P N}

theorem normalize (he : OnEllipse P) (hn : 0<P.card) :
    ∃ F : PlaneMap,UnitSet (P.image F) ∧ 1∈P.image F := by
  obtain ⟨F,T,ht,hu,ha⟩ := as_circle he hn
  refine ⟨F,?_⟩
  rw [ht]
  exact ⟨hu,mem_coords.mpr ha⟩

theorem class_exact (h : affineClass P=affineClass Q) (he : ExactOrder Q N) :
    ExactOrder P N := by
  obtain ⟨L,rfl⟩ := affineClass_eq_iff.mp h.symm
  exact Margin.exact_image he L

theorem realize (hP : Regular P) (hn : 5≤P.card)
    (hu : UnitSet (P.image F)) (ho : 1∈P.image F)
    (hh : N∈AngleSieve.spectrum (anchor ho) (angles (P.image F))) :
    ∃ G E,Copy.Trace P G E ∧ OnEllipse (P.image G) ∧ ExactOrder (P.image G) N := by
  obtain ⟨v,hv,hp⟩ := hh
  obtain ⟨U,V,hm,hs,ha,hb⟩ := copy_angles hu ho (hv.normal (Ranging.normal ho)) hv.2.2
  have hc : 5≤((P.image F).image U).card := by
    rwa [card_image_of_injOn hm.inj,card_image_of_injective _ F.injective]
  have he := (indexed_exact hv.1 hs ha hc hb).mpr hp
  obtain ⟨G,E,hg,hl⟩ := lift_match hP hu (by omega) hm hs
  exact ⟨G,E,hg,ellipse_back hl ⟨AffineEquiv.refl ℝ ℂ,hs⟩,class_exact hl he⟩

theorem into_orders (hr : stable R) (hp : R P) (hP : Regular P) (hn : 5≤P.card)
    (hu : UnitSet (P.image F)) (ho : 1∈P.image F) :
    AngleSieve.spectrum (anchor ho) (angles (P.image F)) ⊆ orders P.card R := by
  intro N hh
  obtain ⟨G,E,hg,he,ht⟩ := realize hP hn hu ho hh
  exact ⟨_,card_image_of_injOn hg.inj,he,hg.new.sep,hr hp hg he,ht⟩

end Turn.Frequency

end Directions
