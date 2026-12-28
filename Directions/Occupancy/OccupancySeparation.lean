module

public import Directions.Occupancy.OccupancyFront

/-!
# Strictly separating an exterior observer
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

theorem exclude (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card) (hx : x ∈ P)
    (hi : x ∉ interior (convexHull ℝ (V : Set ℂ))) :
    x ∉ convexHull ℝ (↑(V.erase x) : Set ℂ) := by
  intro he
  have hc : convexHull ℝ (↑(insert x V) : Set ℂ) =
      convexHull ℝ (↑(V.erase x) : Set ℂ) := by
    have he' := subset_insert x (V.erase x)
    rw [insert_erase_eq_insert] at he'
    refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_mono (coe_subset.mpr he'))
    rw [← insert_erase_eq_insert,coe_insert]
    exact Set.insert_subset he (subset_convexHull ℝ _)
  have hm := hg.mono (insert_subset hx hs)
  have hne := hm.hull_interior (hn.trans (card_le_card (subset_insert x V)))
  have hv := hm.vertex_of_not_interior (mem_insert_self ..)
    (fun h => hi (interior_mono (convexHull_mono (coe_subset.mpr (erase_subset ..)))
      (hc ▸ h))) hne
  unfold Vertex at hv
  rw [hc] at hv
  exact notMem_erase x V (extremePoints_convexHull_subset hv)

theorem strict_det (hg : General P) (hs : V ⊆ P) (hn : 3 ≤ V.card) (hx : x ∈ P)
    (hi : x ∉ interior (convexHull ℝ (V : Set ℂ))) :
    ∃ u : ℂ, ∀ a ∈ V.erase x, 0 < det u (a-x) := by
  obtain ⟨f,t,hx,hf⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _)
    (((V.erase x).finite_toSet).isCompact_convexHull ℝ).isClosed (exclude hg hs hn hx hi)
  obtain ⟨u,hu⟩ := func_det f
  refine ⟨u,fun a ha => ?_⟩
  rw [hu,map_sub]
  exact sub_pos.mpr (hx.trans (hf a (subset_convexHull ℝ _ ha)))

end Occupancy
end Directions
