module

public import Directions.Conic.SpinFill

/-!
# Bounds with no loss when every squared point occurs as a chord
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

theorem one_wide (hP : Regular P) (hs : V⊆P.image F)
    (hu : ∀ z∈V, ‖z‖=1) (h₁ : 1∈V)
    (hm : (lines P).card + vacancies P i + 4*(P.card-V.card) < 2*P.card)
    (hl : (lines P).card+2*(P.card-V.card)+5≤2*P.card) :
    ∃ h, 0<h ∧ OneLayer V h := by
  obtain ⟨A,rfl⟩ := exists_lift hu
  have ha : (1:ℂˣ)∈A := mem_coords.mp h₁
  rw [card_coords] at hm hl
  obtain ⟨hg,hl⟩ := group_wide hP hs hu ha hm hl
  have hd := card_pos.mpr hg.nonempty
  have hb : A⊆A/A := fun x hx => by simpa using div_mem_div hx ha
  exact ⟨_,hd,OneLayer.of_dense hd ((coords_mono hb).trans_eq hg.coords_eq_roots) (by simpa)⟩

theorem center_wide (hP : Regular P) (he : EllipseOrCentre P)
    (hm : (lines P).card + vacancies P i + 4 < 2*P.card) :
    ∃ F : PlaneMap, P.image F⊆roots (lines P).card := by
  obtain ⟨F,V,hs,hu,h₁,hQ⟩ := positioned he (by omega)
  have hl := card_image_of_injective P F.injective
  have hd : (codes (P.image F)).card=(lines P).card := by rw [card_codes_affine,card_lines]
  have hb : P.card≤V.card+1 := by
    rcases hQ with hq|hq <;> rw [hq] at hl
    · omega
    exact hl.ge.trans (card_insert_le ..)
  have he := vacancies_lower hP (by omega) i
  obtain ⟨h,hp,hL⟩ := one_wide hP hs hu h₁ (i:=i) (by omega) (by omega)
  rcases hQ with hq|hq
  · rw [hq,hL.card hp] at hd
    exact ⟨F,by rw [hq,←hd];exact hL.sub⟩
  have hg := hP.gen.image_affine F
  rw [hq] at hg hd
  have ht := hL.large hp (hg.antipodeFree hu) hu
  omega

theorem pure_wide (hP : Regular P) (he : OnEllipse P)
    (hm : (lines P).card + vacancies P i < 2*P.card)
    (hl : (lines P).card+5≤2*P.card) :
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
  obtain ⟨h,hp,hL⟩ := one_wide hP (Subset.refl _) ht h₁ (i:=i) (by
    rw [card_image_of_injective _ L.injective]; omega) (by rw [card_image_of_injective _ L.injective];omega)
  have hd : (lines P).card=h := by rw [card_lines,←card_codes_affine L,hL.card hp]
  exact ⟨L,by rw [hd];exact hL.sub⟩

end Turn

end Directions
