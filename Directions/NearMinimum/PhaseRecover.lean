module

public import Directions.NearMinimum.PhaseTemplates

/-!
# Recovering the full rotational order from any allowed deletion

The unrestricted product set is unchanged by deleting fewer than
half a layer. Its stabilizer is exactly the group of h-th roots.
This determines h without first knowing the number of polygons.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Pointwise

namespace Directions

namespace Phase

variable {N h : ℕ} {S T D : Finset ℂ} {c x y : ℂ}

theorem Template.orbit (hS : Template S N h) (ht : D.card < h) (hx : x ∈ S) :
    ∃ u ∈ roots h, u*x ∈ S \ D := by
  have hn := unit_ne (hS.units _ hx)
  by_contra! hh
  have hr : roots h ⊆ D.image (·/x) := by
    intro u hu
    have hd : u*x ∈ D := by_contra fun he => hh u hu (mem_sdiff.mpr ⟨hS.stable hu hx,he⟩)
    exact mem_image.mpr ⟨_,hd,mul_div_cancel_right₀ _ hn⟩
  have := (card_le_card hr).trans card_image_le
  rw [card_roots hS.properties.1.pos] at this
  omega

theorem Template.product (hS : Template S N h) (ht : 2*D.card < h) :
    (S \ D)*(S \ D) = S*S := by
  refine Subset.antisymm (Finset.mul_subset_mul sdiff_subset sdiff_subset) ?_
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  have hn := unit_ne (hS.units _ hx)
  have hm := unit_ne (hS.units _ hy)
  by_contra hh
  have hr : roots h ⊆ D.image (·/x) ∪ D.image (y/·) := by
    intro u hu
    have ho := hS.properties.1
    have hu' := unit_ne (roots_unit ho.pos hu)
    by_cases ha : u*x ∈ D
    · exact mem_union_left _ (mem_image.mpr ⟨_,ha,mul_div_cancel_right₀ _ hn⟩)
    have hb : y/u ∈ D := by
      by_contra h
      have hv : y/u ∈ S := by
        rw [div_eq_mul_inv,mul_comm]
        exact hS.stable (inv_mem_roots ho.pos hu) hy
      exact hh (mem_mul.mpr ⟨_,mem_sdiff.mpr ⟨hS.stable hu hx,ha⟩,_,mem_sdiff.mpr ⟨hv,h⟩,
        by rw [mul_comm u,mul_assoc,mul_div_cancel₀ _ hu']⟩)
    exact mem_union_right _ (mem_image.mpr ⟨_,hb,div_div_cancel₀ hm⟩)
  have hh' := ((card_le_card hr).trans (card_union_le ..)).trans
    (Nat.add_le_add card_image_le card_image_le)
  rw [card_roots hS.properties.1.pos] at hh'
  omega

theorem Template.product_period (hS : Template S N h) :
    (∀ z ∈ S*S, c*z ∈ S*S) ↔ c ∈ roots h := by
  constructor
  · intro ht
    have hc : c ∈ S*S := by
      have := ht _ (mul_mem_mul hS.base hS.base)
      simpa using this
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hc
    have hr := mul_mem_roots hS.twice (hS.sub hu) (hS.sub hv)
    have hn := unit_ne (roots_unit hS.twice hr)
    have hp := hS.gap
    have hz := hS.nz hp
    have hh : target N/(u*v) ∈ holes S N := by
      refine mem_sdiff.mpr ⟨?_,?_⟩
      · rw [div_eq_mul_inv]
        exact mul_mem_roots hS.twice (mem_sdiff.mp hp).1 (inv_mem_roots hS.twice hr)
      intro he
      exact (mem_sdiff.mp hp).2 (by simpa only [mul_div_cancel₀ _ hn] using ht _ he)
    have hi := hS.ratio hh hp
    rw [div_div_cancel₀ hz,hS.period] at hi
    exact hi
  intro hc z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp hz
  rw [← mul_assoc]
  exact mul_mem_mul (hS.stable hc hx) hy

theorem Template.recovered (hS : Template S N h) (ht : 2*D.card < h) :
    (∀ z ∈ (S\D)*(S\D), c*z ∈ (S\D)*(S\D)) ↔ c ∈ roots h := by
  rw [hS.product ht,hS.product_period]

end Phase

end Directions
