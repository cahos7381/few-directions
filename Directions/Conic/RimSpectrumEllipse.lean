module

public import Directions.Conic.JamisonLayers
public import Directions.Conic.PencilSharp
public import Directions.Conic.JamisonCompletion
public import Directions.Occupancy.NearTwo
public import Directions.Conic.EndpointCount

/-!
# Two circular layers above the sharp threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace RimSpectrum

open scoped Classical Pointwise
open Wiring Wiring.Sectors Turn Turn.Petals Jet Corners
variable {n m h : ℕ} {P A : Finset ℂ} {p g : ℂ} {F : PlaneMap}

/-- Two circular cosets, with no coincidence among the first four cosets. -/
def Circular (P : Finset ℂ) (h : ℕ) : Prop :=
  ∃ (g : ℂ) (F : PlaneMap), ‖g‖=1 ∧ Shapes.Distinct (g^h) 4 ∧
    P.image F ⊆ Petals.layers g h 2

/-- The second family includes the centre and only rim points may be deleted. -/
def Central (P : Finset ℂ) (h : ℕ) : Prop :=
  Odd h ∧ ∃ D⊆rim h, affineClass P = shapeOf h D

theorem lifted (hg : General P) (hn : 2000≤P.card)
    (hm : 5*(lines P).card≤8*P.card) (hc : Chief P 2) : EllipseOrCentre P := by
  obtain ⟨A,ha,he,hl,-⟩ := hc
  apply conic_rigid hg ha (by omega) he (by omega)
  nlinarith [show P.card ≤ 3*(2*A.card-(lines P).card) by omega]

theorem layers_of_two (ht : TwoLayers A h g) : A ⊆ Petals.layers g h 2 := by
  intro x hx
  apply mem_layers.mpr
  rcases mem_union.mp (ht.sub hx) with ha|ha
  · exact ⟨0, by decide, x, ha, by simp⟩
  obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
  exact ⟨1, by decide, u, hu, by simp⟩

theorem circular_of_two (hh : 0<h) (ht : TwoLayers (P.image F) h g)
    (hg : ‖g‖=1) (hf : ¬fits P) : Circular P h := by
  have hm : (lines P).card=3*h := by rw [←card_lines_affine F,card_lines,ht.card]
  refine ⟨g,F,hg,?_,layers_of_two ht⟩
  intro j hj hj'
  rcases (show j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl
  · simpa using ht.nontrivial
  · exact ht.square
  intro he
  rw [←pow_mul,mul_comm h] at he
  apply hf
  refine ⟨F,?_⟩
  rw [hm]
  exact (layers_of_two ht).trans (layers_sub hh (by omega) (dvd_mul_left ..) he)

theorem of_ellipse (he : OnEllipse P) (hn : 2000≤P.card)
    (hm : 5*(lines P).card≤8*P.card) (hf : ¬fits P) :
    ∃ h, (lines P).card=3*h ∧ P.card≤2*h ∧ Circular P h := by
  obtain ⟨F,hF⟩ := he
  have hb : ∀ y∈P.image F, ‖y‖=1 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hF x hx
  obtain ⟨G,-,hG,h₁⟩ := normalize_circle hb (card_pos.mp
    (by rw [card_image_of_injective _ F.injective];omega))
  let L := F.trans G
  have hc : ∀ y∈P.image L, ‖y‖=1 := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact (hG _).trans (hF x hx)
  have h₁' : 1∈P.image L := by rw [image_image] at h₁;exact h₁
  have hq : (P.image L).card=P.card := card_image_of_injective _ L.injective
  have ha : (codes (P.image L)).card=(lines P).card := by rw [card_codes_affine,card_lines]
  obtain ⟨h,hp,hs|⟨z,hs⟩⟩ := circle_structure hc h₁' (by unfold productThreshold;omega) (by omega)
  · exact False.elim (hf ⟨L,by rw [←ha,hs.card hp];exact hs.sub⟩)
  have hz := hc _ hs.mem
  have := hs.size hp (unit_ne hz)
  exact ⟨h,ha.symm.trans hs.card,by omega,circular_of_two hp hs hz hf⟩

end RimSpectrum

end Directions
