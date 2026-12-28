module

public import Directions.Conic.RimSpectrumThreshold

/-!
# Equality forces two complete perpendicular polygons and the centre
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

theorem full_of_size (hc : Central P h) (hn : P.card=2*h+1) :
    affineClass P = affineClass (model h) := by
  obtain ⟨ho,D,hd,he⟩ := hc
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have hh := card_deletion ho hd
  rw [←hF,card_image_of_injective _ F.injective] at hh
  have hz : D=∅ := card_eq_zero.mp (by omega)
  simpa [shapeOf,deletion,hz] using he

/-- The only exceptional affine class at exact equality. -/
theorem equality (hn : 2000≤P.card) :
    (General P ∧ Chief P 2 ∧ 2*(lines P).card+3=3*P.card ∧ ¬fits P) ↔
      ∃ h, Odd h ∧ P.card=2*h+1 ∧ affineClass P=affineClass (model h) := by
  constructor
  · rintro ⟨hg,hc,hm,hf⟩
    obtain ⟨h,hl,hq⟩ := obstruction hg hn (by omega) hc hf
    rcases hq with hq|hq
    · have := (circular_info hn (by omega) hq).1
      omega
    exact ⟨h,hq.1,by omega,full_of_size hq (by omega)⟩
  rintro ⟨h,ho,ha,he⟩
  have hz : Central P h := ⟨ho,∅,empty_subset _,by simpa [shapeOf,deletion] using he⟩
  obtain ⟨-,hg,-,hc,hl,hf⟩ := central_info hn (by omega) hz
  exact ⟨hg,hc,by omega,fun H => hf (conic_of_fits (by omega) H)⟩

theorem equality_residue (hn : 2000≤P.card) (hg : General P) (hc : Chief P 2)
    (hm : 2*(lines P).card+3=3*P.card) (hf : ¬fits P) :
    P.card%4=3 ∧ affineClass P=affineClass (model (P.card/2)) := by
  obtain ⟨h,ho,hq,he⟩ := (equality hn).mp ⟨hg,hc,hm,hf⟩
  rw [Nat.odd_iff] at ho
  rw [show P.card/2=h by omega]
  exact ⟨by omega,he⟩

theorem first_minimum (hn : 2000≤n) :
    IsLeast {m : ℕ | ∃ P : Finset ℂ, P.card=n ∧ General P ∧ Chief P 2 ∧
      (lines P).card=m ∧ ¬fits P} (3*firstOrder n) := by
  have h := (first_bounds hn).1
  refine ⟨realize hn h le_rfl,?_⟩
  rintro m ⟨P,rfl,hg,hc,rfl,hf⟩
  by_contra! hx
  have := (divisor_lower hn (by omega) hg hc hf).2
  omega

/-- The least obstruction already has an unconditional construction in each residue. -/
theorem first_example (hn : 2000≤n) :
    ∃ P : Finset ℂ, P.card=n ∧ General P ∧ (lines P).card=3*firstOrder n ∧ ¬fits P := by
  obtain ⟨P,hp,hg,-,hl,hf⟩ := realize hn (first_bounds hn).1 le_rfl
  exact ⟨P,hp,hg,hl,hf⟩

end RimSpectrum

end Directions
