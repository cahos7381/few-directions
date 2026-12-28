module

public import Directions.Conic.SpinIsolate

/-!
# Recognizing the sole possible symmetry in the original affine plane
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

theorem restore (hc : P.image F=coords A) (hu : ∀ z∈coords A, ‖z‖=1)
    (h : ∀ v∈A, -v∈A) :
    ∃ c : ℂ, c∉P ∧ ∀ x∈P, 2*c-x∈P := by
  let c := F.symm 0
  have he : F c=0 := F.apply_symm_apply _
  refine ⟨c,?_,?_⟩
  · intro hp
    have hz := hu _ (hc.subset (mem_image_of_mem F hp))
    rw [he,norm_zero] at hz
    exact zero_ne_one hz
  intro x hx
  obtain ⟨v,hv,hx'⟩ := mem_image.mp (show F x∈coords A from hc.subset (mem_image_of_mem _ hx))
  have ht : F (2*c-x) = -F x := by
    have hs := affine_sub F (2*c-x) c
    rw [show 2*c-x-c=-(x-c) by ring,map_neg,←affine_sub,he,sub_zero,sub_zero] at hs
    exact hs
  have hx'' : F (2*c-x)∈P.image F := by
    rw [hc,ht,←hx']
    exact mem_coords.mpr (h v hv)
  obtain ⟨q,hq,he'⟩ := mem_image.mp hx''
  exact F.injective he' ▸ hq

theorem critical (hP : Regular P) (he : OnEllipse P)
    (hm : (lines P).card+4≤2*P.card) (hv : vacancies P i≤2) :
    (∃ F : PlaneMap, P.image F⊆roots (lines P).card) ∨
      ∃ c : ℂ, c∉P ∧ ∀ x∈P, 2*c-x∈P := by
  have hh := lower hP
  obtain ⟨F,A,hc,hu,ha⟩ := as_circle he (by omega)
  have hd : (restricted A).card=(lines P).card := by
    rw [←card_codes_units hu,card_lines,←card_codes_affine F P,hc]
  have hn : P.card=A.card := by rw [←card_image_of_injective _ F.injective,hc,card_coords]
  unfold vacancies at hv
  obtain ⟨a,hₐ⟩ := exists_at (P:=P) (i:=i) (by omega)
  obtain ⟨b,hb⟩ := exists_at (P:=P) (i:=i+1) (by omega)
  have h₂ := defect_le hP hₐ hc.symm.subset hu
  have h₃ := defect_le hP hb hc.symm.subset hu
  have ht : (defect A (label F a)).card+(defect A (label F b)).card≤2 := by omega
  rcases symmetric_or_complete hP hc.symm.subset hu ha hₐ hb ht (by omega) with hw|hs
  · have he' : Wide A (label F a) (label F b) := by unfold Wide;rw [hw];omega
    have hf := he'.track.drift hP hc.symm.subset hu hₐ hb
    have hl := he'.order
    rw [hw] at hl
    exact .inl ⟨_,draw_polygon hc ha (he'.track.group ha hf) (by omega)⟩
  exact .inr (restore hc hu hs)

end Turn

end Directions
