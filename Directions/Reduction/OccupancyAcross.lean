module

public import Directions.Reduction.OccupancyBridge

/-!
# Cross directions between two sets with disjoint convex hulls
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

theorem bridge_lower (hg : General P) (hs : V ⊆ P) (ht : S ⊆ P)
    (hv : V.Nonempty) (hw : S.Nonempty)
    (h : ∀ a ∈ V, ∀ b ∈ S, det u a < det u b) :
    V.card + S.card ≤ (Third.crossCodes V S).card + 1 := by
  obtain ⟨a,ha,b,hb,hm⟩ := bridge hv hw h
  have hn (x) (hx : x ∈ V) (y) (hy : y ∈ S) : x ≠ y :=
    ne_of_apply_ne (det u) (h x hx y hy).ne
  have h₁ : V.image (fan b) ⊆ Third.crossCodes V S := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    exact Third.mem_cross.mpr ⟨x,hx,b,hb,hn x hx b hb,rfl⟩
  have h₂ : S.image (fan a) ⊆ Third.crossCodes V S := by
    intro d hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    exact Third.mem_cross.mpr ⟨a,ha,y,hy,hn a ha y hy,code_sub_swap ..⟩
  have h₃ : V.image (fan b) ∩ S.image (fan a) ⊆ {code (b-a)} := by
    intro d hd
    obtain ⟨hx,hy⟩ := mem_inter.mp hd
    obtain ⟨x,hx,he⟩ := mem_image.mp hx
    obtain ⟨y,hy,hf⟩ := mem_image.mp hy
    rw [fan,code_sub_swap] at he
    have hxy := (slope_code (h a ha y hy) (h x hx b hb)).mpr (hf.trans he.symm)
    obtain ⟨hl,hr⟩ := hm x hx y hy
    have heq := (slope_code (h a ha y hy) (h a ha b hb)).mp (le_antisymm hl (hxy.symm ▸ hr))
    exact mem_singleton.mpr (hf.symm.trans heq)
  have hu := card_le_card (union_subset h₁ h₂)
  have hi := card_le_card h₃
  have hc := card_union_add_card_inter (V.image (fan b)) (S.image (fan a))
  rw [card_image_of_injOn (hg.fan_injective (ht hb) hs (fun hh => hn _ hh _ hb rfl)),
    card_image_of_injOn (hg.fan_injective (hs ha) ht (fun hh => hn _ ha _ hh rfl))] at hc
  rw [card_singleton] at hi
  omega

theorem across (hg : General P) (hs : V ⊆ P) (ht : S ⊆ P)
    (hv : V.Nonempty) (hw : S.Nonempty)
    (hd : Disjoint (convexHull ℝ (V : Set ℂ)) (convexHull ℝ (S : Set ℂ))) :
    V.card + S.card ≤ (Third.crossCodes V S).card + 1 := by
  obtain ⟨f,r,s,h₁,he,h₂⟩ := geometric_hahn_banach_compact_closed (convex_convexHull ℝ _)
    (V.finite_toSet.isCompact_convexHull ℝ) (convex_convexHull ℝ _)
    (S.finite_toSet.isCompact_convexHull ℝ).isClosed hd
  obtain ⟨u,hu⟩ := func_det f
  refine bridge_lower hg hs ht hv hw (u:=u) (fun a ha b hb => ?_)
  rw [hu,hu]
  exact ((h₁ a (subset_convexHull ℝ _ ha)).trans he).trans (h₂ b (subset_convexHull ℝ _ hb))

end Occupancy
end Directions
