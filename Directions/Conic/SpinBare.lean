module

public import Directions.Conic.SpinExact

/-!
# The two directions with at most one unmatched point each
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

theorem as_circle (he : OnEllipse P) (hn : 0<P.card) :
    ∃ (F : PlaneMap) (A : Finset ℂˣ), P.image F=coords A ∧
      (∀ z∈coords A, ‖z‖=1) ∧ 1∈A := by
  obtain ⟨F,hF⟩ := he
  have hu : ∀ z∈P.image F, ‖z‖=1 := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hF x hx
  obtain ⟨G,-,hG,h₁⟩ := normalize_circle hu ((card_pos.mp hn).image _)
  let L := F.trans G
  have hc : P.image L=(P.image F).image G := by rw [image_image];rfl
  have ht (z) (hz : z∈P.image L) : ‖z‖=1 := by
    rw [hc] at hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (hG _).trans (hu x hx)
  rw [←hc] at h₁
  obtain ⟨A,he⟩ := exists_lift ht
  rw [←he] at ht h₁
  exact ⟨L,_,he.symm,ht,mem_coords.mp h₁⟩

theorem draw_polygon (hc : P.image F=coords A)
    (h₁ : 1∈A) (hg : IsFiniteSubgroup (A/A)) (hl : (A/A).card+2<2*A.card) :
    P.image F⊆roots (lines P).card := by
  have hd := card_pos.mpr hg.nonempty
  have hb : A⊆A/A := fun x hx => by simpa using div_mem_div hx h₁
  have he := OneLayer.of_dense hd ((coords_mono hb).trans_eq hg.coords_eq_roots)
    (by simpa)
  rw [card_lines,←card_codes_affine F P,hc,he.card hd]
  exact he.sub

theorem balanced (hP : Regular P) (he : OnEllipse P)
    (hm : (lines P).card+4≤2*P.card)
    (h₀ : (holes P i).card≤1) (h₁ : (holes P (i+1)).card≤1) :
    ∃ F : PlaneMap, P.image F⊆roots (lines P).card := by
  have hh := lower hP
  obtain ⟨F,A,hc,hu,ha⟩ := as_circle he (by omega)
  have hd : (restricted A).card=(lines P).card := by
    rw [←card_codes_units hu,card_lines,←card_codes_affine F P,hc]
  have hn : P.card=A.card := by rw [←card_image_of_injective _ F.injective,hc,card_coords]
  obtain ⟨a,hₐ⟩ := exists_at (P:=P) (i:=i) (by omega)
  obtain ⟨b,hb⟩ := exists_at (P:=P) (i:=i+1) (by omega)
  have h₂ := defect_le hP hₐ hc.symm.subset hu
  have h₃ := defect_le hP hb hc.symm.subset hu
  have h : SmallHoles A (label F a) (label F b) := ⟨hu,by omega,by omega,by omega⟩
  have hf := h.track.drift hP hc.symm.subset hu hₐ hb
  exact ⟨F,draw_polygon hc ha (h.track.group ha hf) (h.order ha hf)⟩

end Turn

end Directions
