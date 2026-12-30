module

public import Lift30.Background.Supports.StretchOutside

/-!
# Charging the cost of every mirror endpoint without overlap
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Energy Incidence
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q u' v' : G}
variable (f : Focus A k c)
include f

theorem Focus.paid_size : (paid A c).card≤(bare A).card+(restricted (single A c)).card := by
  let E := (endpoints A c).filter fun x => x*x∈restricted (single A c)
  have hh : paid A c⊆bare A∪E := by
    intro x hx
    obtain ⟨hv,h⟩ := mem_filter.mp hx
    exact mem_union.mpr (h.imp_right (fun he => mem_filter.mpr ⟨hv,he⟩))
  have hi : Set.InjOn (fun x : G => x*x) (↑E) := by
    intro x hx y hy he
    have ha := (mem_filter.mp hx).1
    have hb := (mem_filter.mp hy).1
    exact f.square (mem_filter.mp ha).1 (mem_filter.mp hb).1 (mate_mem.mp ha).2 he
  have ht : E.image (fun x => x*x)⊆restricted (single A c) :=
    image_subset_iff.mpr (fun x hx => (mem_filter.mp hx).2)
  have hv := card_le_card ht
  rw [card_image_of_injOn hi] at hv
  exact (card_le_card hh).trans ((card_union_le ..).trans (by omega))

theorem Focus.heavy_size :
    ((endpoints A c).filter fun x => x/(c/x)∈heavy A).card≤(heavy A).card := by
  let E := (endpoints A c).filter fun x => x/(c/x)∈heavy A
  have hi : Set.InjOn (fun x => x/(c/x)) (↑E) := by
    intro x hx y hy he
    have ha := (mem_filter.mp hx).1
    have hb := (mem_filter.mp hy).1
    apply f.square (mem_filter.mp ha).1 (mem_filter.mp hb).1 (mate_mem.mp ha).2
    change x/(c/x)=y/(c/y) at he
    rwa [div_div_eq_mul_div,div_div_eq_mul_div,div_left_inj] at he
  have ht : E.image (fun x => x/(c/x))⊆heavy A :=
    image_subset_iff.mpr (fun _ hx => (mem_filter.mp hx).2)
  have hv := card_le_card ht
  rwa [card_image_of_injOn hi] at hv

theorem Focus.count : (endpoints A c).card≤
    2*(bare A).card+2*(restricted (single A c)).card+(heavy A).card := by
  let U := (paid A c).image (c/·)
  let V := (endpoints A c).filter fun x => x/(c/x)∈heavy A
  have hs : endpoints A c⊆(paid A c∪U)∪V := by
    intro x hx
    rcases f.alternative hx with hh|hh|hh
    · exact mem_union_left _ (mem_union_left _ hh)
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨c/x,hh,div_div_cancel ..⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hx,hh⟩)
  have h₁ := card_le_card hs
  have h₂ := card_union_le (paid A c∪U) V
  have h₃ := card_union_le (paid A c) U
  have h₄ : U.card≤(paid A c).card := card_image_le
  have h₅ : V.card≤(heavy A).card := f.heavy_size
  have h₆ := f.paid_size
  omega

end Pressure

end Directions
