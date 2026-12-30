module

public import Lift30.Background.Rigidity.FlankBoth

/-!
# Moving the initial run to an arbitrary position
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Flank

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
def free (g : ℂ) (N t : ℕ) := (powersetCard (t+2) (roots N)).filter fun S =>
  (∃ x∈roots N, shift x (arc g t)⊆S) ∧ (lines S).card=4*t-2

theorem free_eq (hp : 0<N) (g t) : free g N t=
    (roots N ×ˢ peak g N t).image (fun p => shift p.1 p.2) := by
  ext S
  rw [free,mem_filter,mem_powersetCard,mem_image]
  constructor
  · rintro ⟨⟨hs,hc⟩,⟨x,hx,hv⟩,hm⟩
    have hn := unit_ne (roots_unit hp hx)
    refine ⟨(x,shift x⁻¹ S),mem_product.mpr ⟨hx,peak_iff.mpr ?_⟩,?_⟩
    · have h : shift x⁻¹ (shift x (arc g t))⊆shift x⁻¹ S := image_mono _ hv
      rw [shift_back hn] at h
      exact ⟨shift_roots hp (inv_mem_roots hp hx) hs,h,
        by rw [shift_size (inv_ne_zero hn),hc],by rw [shift_lines (inv_ne_zero hn),hm]⟩
    simp only [shift_comp,mul_inv_cancel₀ hn,shift_one]
  rintro ⟨⟨x,T⟩,h,rfl⟩
  obtain ⟨hx,hs⟩ := mem_product.mp h
  obtain ⟨hs,ha,hc,hm⟩ := peak_iff.mp hs
  have hn := unit_ne (roots_unit hp hx)
  exact ⟨⟨shift_roots hp hx hs,by rw [shift_size hn,hc]⟩,⟨x,hx,image_mono _ ha⟩,
    by rw [shift_lines hn,hm]⟩

theorem free_size (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    (free g N t).card=2*N*classCount N t := by
  rw [free_eq hp,card_image_of_injOn,card_product,card_roots hp,peak_size ht hp hg]
  · ring
  rintro ⟨x,S⟩ ha ⟨y,T⟩ hb he
  obtain ⟨hx,hs⟩ := mem_product.mp ha
  obtain ⟨hy,hv⟩ := mem_product.mp hb
  obtain ⟨b,c,hf,rfl⟩ := (model ht hp hg).mp hs
  obtain ⟨p,q,hq,rfl⟩ := (model ht hp hg).mp hv
  have hn := unit_ne (roots_unit hp hy)
  have h : shift (y⁻¹*x) (vertices g t b c)=vertices g t p q := by
    change shift x _=shift y _ at he
    rw [←shift_comp,he,shift_back hn]
  obtain ⟨h₁,rfl,rfl⟩ := hf.rigid hq ht hg
    (mul_ne_zero (inv_ne_zero hn) (unit_ne (roots_unit hp hx))) h
  have hxy : x=y := (div_eq_one_iff_eq hn).mp (by rwa [←inv_mul_eq_div])
  rw [hxy]

end Turn.Flank

end Directions
