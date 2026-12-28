module

public import Directions.Conic.SpinOrbit

/-!
# Counting losses of a reflection on the circular part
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

theorem reflected (hP : Regular P) (ha : At P i a) (he : Edge P i x y)
    (hx : ‖F x‖=1) (hy : ‖F y‖=1) :
    phase F a= -(F x * F y) := by
  have hh := phase_affine F he.ne.symm (hP.fan_edge he)
  rwa [ha.eq he,code_chord hy hx (F.injective.ne he.ne.symm),mul_comm] at hh

theorem partner (hP : Regular P) (ha : At P i a)
    (he : Edge P i x y) (hu : ∀ z∈coords A, ‖z‖=1)
    (hv : v∈A) (hx : F x=(v:ℂ)) (hy : F y∈coords A) : label F a/v∈A := by
  have hr := reflected hP ha he (hu _ (hx.symm ▸ mem_coords.mpr hv)) (hu _ hy)
  have ht : (↑(label F a/v) : ℂ) = F y := by
    rw [Units.val_div_eq_div_val,label_val,hr,neg_neg,hx,mul_comm,mul_div_cancel_right₀ _ v.ne_zero]
  exact mem_coords.mp (ht.symm ▸ hy)

theorem defect_le (hP : Regular P) (ha : At P i a) (hs : coords A⊆P.image F)
    (hu : ∀ z∈coords A, ‖z‖=1) :
    (defect A (label F a)).card ≤ (holes P i).card+(P.card-A.card) := by
  let E := (P.image F) \ coords A
  let C := E.image (next P i ∘ F.symm)
  have hh : C.card≤P.card-A.card := by
    apply card_image_le.trans
    rw [card_sdiff_of_subset hs,card_image_of_injective _ F.injective,card_coords]
  apply le_trans _ ((card_union_le (holes P i) C).trans (Nat.add_le_add_left hh _))
  apply card_le_card_of_injOn (fun u : ℂˣ => F.symm (u:ℂ))
  · intro v hv
    obtain ⟨hv,hn⟩ := mem_filter.mp hv
    obtain ⟨x,hx,he⟩ := mem_image.mp (hs (mem_coords.mpr hv))
    dsimp only
    rw [←he,AffineEquiv.symm_apply_apply]
    by_cases hg : active P i x
    · have hq := hg.next
      have hk : F (next P i x)∈E := mem_sdiff.mpr
        ⟨mem_image_of_mem _ hq.snd,fun hy => hn (partner hP ha hq hu hv he hy)⟩
      exact mem_union_right _ (mem_image.mpr ⟨_,hk,by simp [hP.reverse]⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨hx,hg⟩)
  exact (F.symm.injective.comp Units.val_injective).injOn

end Turn

end Directions
