module

public import Directions.Conic.JetConsequences

/-!
# Canonical completion and the sharp three-halves problem
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Jet
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


variable {A B : Finset ℂ} {p : ℂ}

/-- Every injective first coordinate satisfies the cubic projection identity. -/
theorem jamison_projection_cube (hg : General P)
    (hm : 2*(lines P).card+3<3*P.card) (L : PlaneMap)
    (hx : Set.InjOn Complex.re ↑(P.image L)) :
    ∑ x∈P.image L, ((∏ y∈(P.image L).erase x, (x.re-y.re))⁻¹)^3=0 :=
  inverse_cube ⟨hg.image_affine L,hx⟩ (by
    rwa [card_lines_affine,card_image_of_injective _ L.injective])

theorem jamison_extend_point (hg : General P) (hp : p∉P) :
    (General (insert p P) ∧ (lines (insert p P)).card=(lines P).card) ↔
    ∀ x∈P, accepts P p x :=
  grows_size.symm.trans (grows_iff hg hp)

/-- In particular this test only needs a threshold number of witnesses. -/
theorem jamison_extend_threshold (hg : General P) (hp : p∉P)
    (hh : 2*(lines P).card+2<3*P.card) :
    (General (insert p P) ∧ (lines (insert p P)).card=(lines P).card) ↔
    2*((lines P).card+1-P.card)<(hits P p).card := by
  rw [←grows_size,grow_test hg hp (by unfold slack;omega)]
  unfold slack
  omega

/-- The statement includes the equality case of the proposed barrier. -/
theorem jamison_canonical_completion (hg : General P) (hn : 3≤P.card)
    (hm : 2*(lines P).card+2≤3*P.card) :
    ∃! A : Finset ℂ,
      P⊆A ∧ General A ∧ (lines A).card=(lines P).card ∧
      ∀ B : Finset ℂ,P⊆B → (General B ∧ (lines B).card=(lines P).card ↔ B⊆A) :=
  Jet.unique hg hn hm

theorem jamison_completion_rigid (hc : Jet.complete P A) (hn : 2500≤P.card)
    (hm : (lines P).card+2<2*P.card) :
    (∃ F : PlaneMap,P.image F⊆roots (lines P).card) ↔ A.card=(lines P).card :=
  hc.full_iff hn hm

theorem jamison_three_halves_reduction (hn : 2500≤n) :
    rigid_above n ↔ add_above n :=
  reduction hn

theorem jamison_three_halves_cases (hg : General P) (hn : 1152000000≤P.card)
    (hm : 2*(lines P).card + 3 < 3*P.card) :
    (fits P ↔ ∀ x∈P,Vertex P x) ∧
    (fits P ↔ ∃ A⊆P, OnConic A ∧ 2*P.card≤3*A.card) ∧
    (∀ V⊆P,(∀ x∈V,Vertex V x) → 2*10^93*P.card^7≤V.card^10 → fits P) :=
  ⟨convex_equiv hg (by omega) hm,two_thirds_iff hg hn hm,fun _ => large_convex_subset hg hn hm⟩

theorem jamison_three_halves_examples (N : ℕ) :
    ∃ P : Finset ℂ,N≤P.card ∧ General P ∧ SingleInterior P 0 ∧
      2*(lines P).card+3=3*P.card ∧ ¬fits P :=
  sharp_examples N

end Directions
