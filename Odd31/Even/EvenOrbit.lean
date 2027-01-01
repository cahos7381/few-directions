/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenComplete
public import Atlas31.SporadicCensus

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

/-- Orbit under affine automorphisms of the unmarked point set. -/
def pointOrbit (P : Finset ℂ) (x : ℂ) : Set ℂ :=
  {y | ∃ F : PlaneMap, P.image F = P ∧ F x = y}

/-- The number of inequivalent choices of a marked point. -/
def orbitCount (P : Finset ℂ) := (P.image (pointOrbit P)).card

/-- The number of punctured sporadic affine classes of a specified order. -/
def puncturedCensus (n : ℕ) :=
  ∑ Q ∈ sporadics.toFinset, if Q.card=n+1 then orbitCount Q else 0

theorem pointOrbit_self (P : Finset ℂ) (x : ℂ) : x ∈ pointOrbit P x :=
  ⟨AffineEquiv.refl ℝ ℂ,image_id,rfl⟩

theorem pointOrbit_subset (hx : x ∈ P) : pointOrbit P x ⊆ (P : Set ℂ) := by
  rintro y ⟨F,hF,rfl⟩
  rw [←hF]
  exact mem_image_of_mem F hx

theorem pointOrbit_eq : pointOrbit P x = pointOrbit P y ↔
    ∃ F : PlaneMap, P.image F = P ∧ F x = y := by
  refine ⟨fun h => show y ∈ pointOrbit P x by rw [h];exact pointOrbit_self _ _,?_⟩
  rintro ⟨F,hF,rfl⟩
  ext z
  constructor
  · rintro ⟨G,hG,hz⟩
    refine ⟨F.symm.trans G,?_,by simpa using hz⟩
    change P.image (G ∘ F.symm) = _
    have he : P.image F.symm=P := by simpa only [hF] using image_affine_symm F P
    rw [←image_image,he,hG]
  rintro ⟨G,hG,hz⟩
  refine ⟨F.trans G,?_,hz⟩
  change P.image (G ∘ F) = _
  rw [←image_image,hF,hG]

theorem punch_eq_orbit (hp : Critical P) (hx : x ∈ P) (hy : y ∈ P) :
    affineClass (P.erase x) = affineClass (P.erase y) ↔ pointOrbit P x = pointOrbit P y := by
  rw [affineClass_eq,pointOrbit_eq]
  exact exists_congr fun F => erase_image_iff hp hp hx hy F

def punctures (P : Finset ℂ) : Finset (Set (Finset ℂ)) :=
  P.image fun x => affineClass (P.erase x)

theorem punctures_card (hp : Critical P) : (punctures P).card = orbitCount P := by
  apply card_image_eq_of_fibers
  exact fun _ hx _ hy => punch_eq_orbit hp hx hy

end Directions.Critical
