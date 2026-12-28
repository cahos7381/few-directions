module

public import Directions.Conic.SpinCenter

/-!
# Two adjacent directions test an arbitrary subset of an ellipse
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

theorem pure (hP : Regular P) (he : OnEllipse P)
    (hm : (lines P).card + vacancies P i + 2 < 2*P.card) :
    ∃ F : PlaneMap, P.image F⊆roots (lines P).card := by
  obtain ⟨F,hF⟩ := he
  have hu : ∀ z∈P.image F, ‖z‖=1 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hF x hx
  obtain ⟨G,-,hG,h₁⟩ := normalize_circle hu ((card_pos.mp (by omega : 0<P.card)).image _)
  let L := F.trans G
  have hc : P.image L=(P.image F).image G := by rw [image_image]; rfl
  have ht (z) (hz : z∈P.image L) : ‖z‖=1 := by
    rw [hc] at hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (hG _).trans (hu x hx)
  rw [←hc] at h₁
  obtain ⟨h,hp,hL⟩ := circle_one hP (Subset.refl _) ht h₁ (i:=i) (by
    rw [card_image_of_injective _ L.injective]; omega)
  have hd : (lines P).card=h := by rw [card_lines,←card_codes_affine L,hL.card hp]
  exact ⟨L,by rw [hd];exact hL.sub⟩

end Turn

end Directions
