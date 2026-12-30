module

public import Lift30.Background.Rigidity.IsleCertificate

/-!
# Rotation normalization within each affine class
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
theorem convert (hp : 0<N) (hg : IsPrimitiveRoot g N) (hs : S⊆roots N) :
    ∃ A⊆range N, grid g A=S := by
  have hr : grid g (range N)=roots N := eq_of_subset_of_card_le
    (subset hp hg _) (by rw [size hg (Subset.refl _),card_range,card_roots hp])
  rw [←hr] at hs
  exact subset_image_iff.mp hs

theorem choose (hp : 0<N) (hg : IsPrimitiveRoot g N) (hs : S⊆roots N) :
    ∃ C⊆range N, Balanced N C ∧ affineClass (grid g C)=affineClass S := by
  obtain ⟨A,ha,he⟩ := convert hp hg hs
  let family := (range N).powerset.filter fun C => affineClass (grid g C)=affineClass S
  have hh : A∈family := mem_filter.mpr ⟨mem_powerset.mpr ha,by rw [he]⟩
  obtain ⟨C,hc,hm⟩ := family.exists_min_image (fun X => ∑ i∈X, i) ⟨A,hh⟩
  obtain ⟨hv,hl⟩ := mem_filter.mp hc
  have ht := mem_powerset.mp hv
  refine ⟨C,ht,moment_min ht ?_,hl⟩
  intro j hj
  have h := mem_range.mp (ht hj)
  apply hm
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr (image_subset_iff.mpr
    (fun _ hv => mem_range.mpr (back_lt (mem_range.mp (ht hv)) h))),?_⟩
  have hx : shift (g^j) (grid g (C.image (back N j)))=grid g C := rotated hg h C
  rw [shift_rotate (pow_ne_zero _ (hg.ne_zero hp.ne'))] at hx
  rw [←hx,affineClass_image] at hl
  exact hl

theorem Atlas.find (f : Atlas N n m W pool) (hg : IsPrimitiveRoot g N)
    (hs : S⊆roots N) (hc : S.card=n) (hl : (lines S).card=m) :
    ∃ A∈W, affineClass (grid g A)=affineClass S := by
  obtain ⟨C,hC,hb,he⟩ := choose f.pos hg hs
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  rw [←hF,card_image_of_injective _ F.injective,size hg hC] at hc
  rw [←hF,card_lines,card_codes_affine,←card_lines] at hl
  have hd : (labels N C).card=m := (label_count f.pos hg hC).symm.trans hl
  obtain ⟨w,hw,hr⟩ := covered (pool:=pool) hC hb (by rw [hc,hd];exact f.search)
  obtain ⟨A,ha,j,-,hj⟩ := f.includeAll w hw
  refine ⟨A,ha,?_⟩
  rw [read_eq hC hr] at hj
  rcases hj with rfl|rfl
  · rw [←spin f.pos hg,affineClass_image,he]
  rw [←mirror f.pos hg hC,affineClass_image,he]

end Turn.Isle

end Directions
