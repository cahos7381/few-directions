module

public import Lift30.Background.Rigidity.IsleWindows
public import Lift30.Background.Rigidity.IsleTwentyFour

/-!
# A unique consecutive triple for every primitive generator
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Isle

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Mask
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M s z offset fuel mask rem : ℕ}
variable {pool : List ℕ} {W : Finset (Finset ℕ)}
theorem triple (hg : IsPrimitiveRoot g 24) (hs : S⊆roots 24)
    (hc : S.card=7) (hl : (lines S).card=20) : (centers g S).card=1 := by
  have h : S∈samples 24 7 20 :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,hc⟩,hl⟩
  rw [atlas24.all_samples hg] at h
  obtain ⟨⟨A,F⟩,ha,rfl⟩ := mem_image.mp h
  obtain ⟨hA,hF⟩ := mem_product.mp ha
  have hm : ∀ X∈reps24, (middle 24 X).card=1 := by decide +kernel
  change (centers g ((grid g A).image F)).card=1
  have hp := atlas24.pos
  have hv := (atlas24.valid _ hA).1
  have hw : middle 24 A⊆range 24 := (filter_subset ..).trans hv
  rw [centers_image hp hg hF,card_image_of_injective _ F.injective,centers_grid hp hg hv,
    size hg hw,hm _ hA]

end Turn.Isle

end Directions
