module

public import Directions.Conic.SpinDisk

/-!
# A possible center is excluded by two consecutive large matchings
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

theorem positioned (he : EllipseOrCentre P) (hn : 2≤P.card) :
    ∃ (F : PlaneMap) (V : Finset ℂ), V⊆P.image F ∧ (∀ x∈V, ‖x‖=1) ∧ 1∈V ∧
      (P.image F=V ∨ P.image F=insert 0 V) := by
  obtain ⟨F,hF⟩ := he
  let A := (P.image F).erase 0
  have ha : A.Nonempty := by
    apply card_pos.mp
    have hh := card_image_of_injective P F.injective
    unfold A
    rw [card_erase_eq_ite]
    split <;> omega
  have hu (z) (hz : z∈A) : ‖z‖=1 := by
    obtain ⟨hn,hz⟩ := mem_erase.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (hF x hx).resolve_left hn
  obtain ⟨G,hg,hG,h₁⟩ := normalize_circle hu ha
  have hcomp : P.image (F.trans G)=(P.image F).image G := by rw [image_image];rfl
  refine ⟨F.trans G,A.image G,?_,?_,h₁,?_⟩
  · rw [hcomp]
    exact image_mono _ (erase_subset ..)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact (hG _).trans (hu x hx)
  rw [hcomp]
  by_cases hz : 0∈P.image F
  · right
    rw [←hg,←image_insert,show insert 0 A=P.image F from insert_erase hz]
  left
  rw [show A=P.image F from erase_eq_of_notMem hz]

theorem ellipse (hP : Regular P) (he : EllipseOrCentre P)
    (hm : (lines P).card + vacancies P i + 6 < 2*P.card) :
    ∃ F : PlaneMap, P.image F⊆roots (lines P).card := by
  obtain ⟨F,V,hs,hu,h₁,hQ⟩ := positioned he (by omega)
  have hl := card_image_of_injective P F.injective
  have hd : (codes (P.image F)).card=(lines P).card := by rw [card_codes_affine,card_lines]
  have hb : P.card≤V.card+1 := by
    rcases hQ with hq|hq <;> rw [hq] at hl
    · omega
    exact hl.ge.trans (card_insert_le ..)
  obtain ⟨h,hp,hL⟩ := circle_one hP hs hu h₁ (i:=i) (by omega)
  rcases hQ with hq|hq
  · rw [hq,hL.card hp] at hd
    exact ⟨F,by rw [hq,←hd];exact hL.sub⟩
  have hg := hP.gen.image_affine F
  rw [hq] at hg hd
  have ht := hL.large hp (hg.antipodeFree hu) hu
  omega

end Turn

end Directions
