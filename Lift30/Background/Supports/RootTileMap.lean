module

public import Lift30.Background.Results.JamisonAbelianCover

/-!
# Passing from a perfect quotient to a complete restricted product set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B H : Finset G} {x y z p : G}
  {d r n m k : ℕ}
variable {K : Type*} [CommGroup K] [DecidableEq K]

omit [DecidableEq K] in
theorem lift_inj (g : G →* K) (hn : 3≤A.card)
    (hi : Set.InjOn g (↑(restricted A))) : Set.InjOn g (↑A) := by
  intro x hx y hy he
  obtain ⟨z,hz,h⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y} : Finset G).card<A.card from lt_of_le_of_lt card_le_two hn)
  simp only [mem_insert,mem_singleton,not_or] at h
  exact mul_left_cancel (hi (mul_mem_restricted hz hx h.1) (mul_mem_restricted hz hy h.2)
    (by rw [map_mul,map_mul,he]))

theorem mapped_subset (A : Finset G) (g : G →* K) :
    restricted (A.image g)⊆(restricted A).image g := by
  intro z hz
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_restricted.mp hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨_,mul_mem_restricted hu hv (ne_of_apply_ne g hn),map_mul ..⟩

theorem mapped (g : G →* K) (hi : Set.InjOn g (↑A)) :
    restricted (A.image g)=(restricted A).image g := by
  refine Subset.antisymm (mapped_subset ..) (image_subset_iff.mpr ?_)
  intro z hz
  obtain ⟨x,hx,y,hy,hn,rfl⟩ := mem_restricted.mp hz
  rw [map_mul]
  exact mul_mem_restricted (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    (fun he => hn (hi hx hy he))

theorem square_mem (hg : IsFiniteSubgroup (restricted A)) (hn : 3≤A.card)
    (hx : x∈A) : x*x∈restricted A := by
  have hi : 1<(A.erase x).card := by rw [card_erase_of_mem hx];omega
  obtain ⟨u,hu,v,hv,h⟩ := one_lt_card.mp hi
  obtain ⟨h₁,h₂⟩ := mem_erase.mp hu
  obtain ⟨h₃,h₄⟩ := mem_erase.mp hv
  have hh := hg.div_mem (hg.mul_mem (mul_mem_restricted hx h₂ h₁.symm)
    (mul_mem_restricted hx h₄ h₃.symm)) (mul_mem_restricted h₂ h₄ h)
  rwa [mul_mul_mul_comm x u, mul_div_cancel_right] at hh

theorem shift (hg : IsFiniteSubgroup (restricted A)) (hn : 3≤A.card) :
    ∃ B, B⊆restricted A ∧ restricted B=restricted A ∧ B.card=A.card := by
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<A.card)
  refine ⟨translate x A,?_,(move_labels ..).trans
    (hg.translate_eq (square_mem hg hn hx)),card_translate ..⟩
  apply image_subset_iff.mpr
  intro y hy
  by_cases h : x=y
  · subst y;exact square_mem hg hn hx
  exact mul_mem_restricted hx hy h

theorem collapse (g : G →* K) (hn : 8≤A.card)
    (ht : 2*(restricted A).card+2*A.card=A.card^2+2)
    (hi : Set.InjOn g (↑(restricted A))) (hg : IsFiniteSubgroup ((restricted A).image g)) :
    A.card=8 ∧ (restricted A).card=25 ∧ ∀ x∈restricted A, (g x)^5=1 := by
  have ha := lift_inj g (by omega) hi
  have h₁ := card_image_of_injOn ha
  have h₂ := card_image_of_injOn hi
  rw [←mapped g ha] at hg h₂
  obtain ⟨B,hb,he,hs⟩ := shift hg (by omega)
  obtain ⟨hx,hy,hz⟩ := jamison_abelian_parameters hg hb (by omega) he
    (by rw [hs,h₁,h₂];exact ht)
  exact ⟨by omega,by omega,fun x hm => hz _ (by rw [mapped g ha];exact mem_image_of_mem _ hm)⟩

end Shell

end Directions
