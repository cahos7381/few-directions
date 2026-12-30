module

public import Addenda.Configurations.LiveTableClass

/-!
# From a moving angle to nonpolygonic realizations of the entire sweep
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Ranging

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay Turn.Copy Cardinal
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
    {n m i j k l N J : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
    {ι : Type} {a : ι} {f h : ι → ℝ}


def realizations (P : Finset ℂ) := {C : Set (Finset ℂ) |
  ∃ G D,Copy.Trace P G D ∧ OnEllipse (P.image G) ∧ affineClass (P.image G)=C}

def escaping (P : Finset ℂ) := {C : Set (Finset ℂ) |
  ∃ G D,Copy.Trace P G D ∧ OnEllipse (P.image G) ∧ Moduli.Escapes (P.image G) ∧
    affineClass (P.image G)=C}

theorem escaping_sub : escaping P⊆realizations P := by
  rintro _ ⟨G,D,h,he,_,rfl⟩
  exact ⟨G,D,h,he,rfl⟩

theorem realizations_sub : realizations P⊆Moduli.classes P.card (lines P).card := by
  rintro _ ⟨G,D,h,he,rfl⟩
  exact ⟨_,card_image_of_injOn h.inj,he,h.count,rfl⟩

theorem free_class (hP : Regular P) (hn : 5≤P.card)
    (hu : UnitSet (P.image F)) (ho : 1∈P.image F) {i : P.image F} {t : ℝ}
    (ht : t∈values (anchor ho) (angles (P.image F)) i) :
    ∃ S,Moduli.Anchored S (Copy.point t) P.card (lines P).card ∧
      affineClass S∈escaping P := by
  obtain ⟨ht,g,hg,hc,rfl⟩ := ht
  obtain ⟨U,V,o,hv,h₁,hm⟩ := copy_angles hu ho hg hc
  let A := (P.image F).image U
  have hp : Copy.point (g i)∈A := by
    rw [←hm];exact mem_image_of_mem _ i.property
  have hb : A.card=P.card := by
    rw [show A=(P.image F).image U from rfl,card_image_of_injOn o.inj,
      card_image_of_injective _ F.injective]
  obtain ⟨G,D,h,hG⟩ := lift_match hP hu (by omega) o hv
  have hs : Moduli.Anchored A (Copy.point (g i)) P.card (lines P).card := by
    refine ⟨hv,h₁,hp,hb,?_⟩
    rw [card_lines,←prod_card,Missed.product_card hu hv o,
      prod_card,←card_lines,card_lines_affine]
  have he : Moduli.Escapes A := by
    rintro N hN ⟨L,hL⟩
    exact (free_point ht).2 N hN (normalized_power hN (S:=A) (by omega) hv h₁ hp hL)
  exact ⟨A,hs,G,D,h,ellipse_back hG hs.ellipse,escape_back hG he,hG⟩

theorem value_mem {i : ι} {t : ℝ} (ht : t∈values a f i) : t∈Set.Ico (0:ℝ) 1 := by
  obtain ⟨_,g,hg,_,rfl⟩ := ht
  exact hg.2 i

end Turn.Ranging

end Directions
