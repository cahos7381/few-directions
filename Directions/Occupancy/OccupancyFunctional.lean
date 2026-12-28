module

public import Directions.Occupancy.OccupancyCensus
public import Directions.Occupancy.Interiors

/-!
# Functional form and the boundary set
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

theorem func_det (f : ℂ →L[ℝ] ℝ) :
    ∃ u : ℂ, ∀ x, det u x = f x := by
  refine ⟨(f I : ℂ) - (f 1 : ℂ) * I, fun x => ?_⟩
  have he : x.re • (1 : ℂ) + x.im • I = x := by
    rw [real_smul,real_smul,mul_one,re_add_im]
  have hh := congrArg f he
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  simp [det,sub_re,sub_im]
  linarith

theorem border_hull (hv : V.Nonempty) (hs : V ⊆ P)
    (ht : P \ innerPoints P ⊆ V) :
    convexHull ℝ (P : Set ℂ) = convexHull ℝ (V : Set ℂ) := by
  refine Set.Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_mono (show (V : Set ℂ) ⊆ (P : Set ℂ) from hs))
  intro x hx
  by_contra h
  obtain ⟨f,t,hf,hy⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((finite_toSet V).isCompact_convexHull ℝ).isClosed h
  obtain ⟨u,hu⟩ := func_det f
  obtain ⟨b,hb⟩ := hv
  have hfb := hf b (subset_convexHull ℝ _ hb)
  have hne : u ≠ 0 := by
    intro he
    rw [←hu,he] at hfb hy
    simp [det] at hfb hy
    linarith
  obtain ⟨a,ha,hmax⟩ := exists_max_image P f ⟨x,hx⟩
  have hm : a ∉ innerPoints P := by
    intro hma
    obtain ⟨z,hz,hz'⟩ := higher (mem_inner.mp hma).2 hne
    rw [hu,hu] at hz'
    exact hz'.not_ge (hmax z hz)
  have hav := ht (mem_sdiff.mpr ⟨ha,hm⟩)
  exact (hmax x hx).not_gt ((hf a (subset_convexHull ℝ _ hav)).trans hy)

end Occupancy
end Directions
