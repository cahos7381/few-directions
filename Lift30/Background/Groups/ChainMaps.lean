module

public import Lift30.Background.Results.JamisonBeads

/-!
# All affine transformations between sufficiently large subsets of a regular polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Brace

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
open Symmetry
def group (N : ℕ) := (roots N).image rotation ∪ (roots N).image reflection

theorem group_mem : F∈group N ↔ (∃ x∈roots N, rotation x=F) ∨
    (∃ x∈roots N, reflection x=F) := by
  rw [group,mem_union,mem_image,mem_image]

theorem member (hp : 0<N) (hs : S⊆roots N) (hc : 5≤S.card) (ht : S.image F⊆roots N) :
    F∈group N := by
  have hu : UnitSet S := fun _ hx => roots_unit hp (hs hx)
  have hv : ∀ x∈S, ‖F x‖=1 := fun _ hx => roots_unit hp (ht (mem_image_of_mem _ hx))
  have he := fixed_centre F hc hu hv
  have hn : F 1≠0 := he ▸ F.injective.ne one_ne_zero
  have hh := card_pos.mp (by omega : 0<S.card)
  apply group_mem.mpr
  rcases orthogonal F he hc hu hv with h|h
  · rw [h,←shift_rotate hn] at ht
    exact .inl ⟨_,shift_param hp hs ht hh,h.symm⟩
  rw [h,←shift_reflect hu hn] at ht
  exact .inr ⟨_,shift_param hp (inverse_sub hp hs) ht hh.inv,h.symm⟩

theorem maps (hp : 0<N) (hf : F∈group N) : (roots N).image F=roots N := by
  apply eq_of_subset_of_card_le _ (by rw [card_image_of_injective _ F.injective])
  have hu : UnitSet (roots N) := fun _ hx => roots_unit hp hx
  rcases group_mem.mp hf with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · rw [←shift_rotate (unit_ne (hu _ hx))]
    exact shift_roots hp hx (Subset.refl _)
  rw [←shift_reflect hu (unit_ne (hu _ hx))]
  exact shift_roots hp hx (inverse_sub hp (Subset.refl _))

theorem group_iff (hn : 5≤N) : F∈group N ↔ (roots N).image F=roots N := by
  have hp : 0<N := by omega
  exact ⟨maps hp,fun h => member hp (Subset.refl _) (by rw [card_roots hp];omega) h.subset⟩

theorem trans (hn : 5≤N) (hf : F∈group N) (hl : L∈group N) : F.trans L∈group N := by
  rw [group_iff hn]
  change (roots N).image (L ∘ F)=_
  rw [←image_image,maps (by omega) hf,maps (by omega) hl]

theorem symm (hn : 5≤N) (hf : F∈group N) : F.symm∈group N := by
  rw [group_iff hn]
  have := image_affine_symm F (roots N)
  rwa [maps (by omega) hf] at this

end Turn.Brace

end Directions
