module

public import Directions.NearMinimum.ViewTwo
public import Directions.Occupancy.ViewBridge
public import Directions.Occupancy.TenthRatio

/-!
# A large convex subset gives all but two points on a conic
-/

@[expose] public section
noncomputable section
open Finset Complex

namespace Directions.Arithmetic.Stair

def NearConic (P : Finset ℂ) : Prop :=
  ∃ S⊆P, OnConic S ∧ P.card≤S.card+2

variable {P V : Finset ℂ}

theorem conic_tenth (hg : General P) (hn : 0 < P.card) (hm : (lines P).card ≤ 2*P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ht : 10^94*P.card^7 ≤ V.card^10) :
    ∃ A ⊆ P, OnConic A ∧ P.card ≤ A.card+2 := by
  obtain ⟨C,hc,hl,ha⟩ := convex_tenth (card_le_card hs) hn ht
  obtain ⟨F,hF⟩ := alternatives hc hl hg hm hs hv ha
  obtain ⟨A,hA,hq,he⟩ := hF.two (hg.image_affine F)
  refine ⟨A.image F.symm,?_,hq.image_affine F.symm,?_⟩
  · have := image_mono F.symm hA
    rwa [image_affine_symm] at this
  rwa [card_image_of_injective _ F.symm.injective,←card_image_of_injective P F.injective]

end Directions.Arithmetic.Stair
