module

public import Lift30.Background.Orders.SightView

/-!
# An off-circle third observer bounds each constant quotient fibre
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

theorem fibre (hg : General P) (hh : 0<h) (hz : c∈P) (hd : a≠b)
    (ha : S ⊆ neighbors P h a) (hb : S ⊆ neighbors P h b) (hc : S ⊆ neighbors P h c)
    (h₁ : a∈P) (h₂ : b∈P)
    (hr : ∀ x∈S, rat a b x = u) (he : ∀ x∈S, ¬special a b c x) : S.card ≤ 18 := by
  rcases eq_empty_or_nonempty S with h|⟨z,hz'⟩
  · simp [h]
  have hv := rat_ne hg hh (back h₁ (ha hz')) (back h₂ (hb hz'))
    (member.mp (ha hz')).1 hd
  rw [hr z hz'] at hv
  have hn := magnify_ne hd hv
  let F := locate a b u
  let w := Directions.code (magnify a b u)
  have hw : ‖w‖ = 1 := unit_code hn
  have hc' : F c ≠ 0 ∧ ‖F c‖ ≠ 1 := by
    have ht := he z hz'
    rw [special,hr z hz',not_or] at ht
    exact ht
  have hs : S.image F ⊆ roots h := by
    refine image_subset_iff.mpr fun x hx => ?_
    unfold F
    rw [locate_eq hd (unit_ne (roots_unit hh (member.mp (hb hx)).2)) (hr x hx)]
    exact (member.mp (ha hx)).2
  have hw' : Duo.Arc (layer h w) h := ⟨hh,w,hw,Subset.refl _⟩
  have hl := (Ray.arc hs hh).old hw' hc'.1 hc'.2
  have hi : Set.InjOn (fun x => w*fan c x) ↑S :=
    fun _ hx _ hy e => injective hg hh hz hc hx hy (mul_left_cancel₀ (unit_ne hw) e)
  rw [←card_image_of_injOn hi]
  refine (card_le_card ?_).trans hl
  refine image_subset_iff.mpr fun x hx => mem_inter.mpr ⟨?_,?_⟩
  · exact mem_image.mpr ⟨F x,mem_image_of_mem F hx,locate_fan a b u c x⟩
  exact mem_image.mpr ⟨fan c x,(member.mp (hc hx)).2,rfl⟩

theorem capped (hg : General P) (hh : 0<h) (h₁ : a∈P) (h₂ : b∈P) (h₃ : c∈P)
    (hd : a≠b) (ha : S⊆neighbors P h a) (hb : S⊆neighbors P h b)
    (hc : S⊆neighbors P h c) (he : ∀ x∈S, ¬special a b c x) :
    bounded S (rat a b) 18 := by
  intro u
  have ht := filter_subset (fun x => rat a b x=u) S
  exact fibre (u:=u) hg hh h₃ hd (ht.trans ha) (ht.trans hb) (ht.trans hc) h₁ h₂
    (fun x hx => (mem_filter.mp hx).2) (fun x hx => he x (ht hx))

end Sight

end Directions
