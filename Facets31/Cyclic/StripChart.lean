/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Cyclic.StripTemplates

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Levels

namespace Strip

namespace Spectrum

open GrowthTypes IntermediateField
variable {d m : ℕ} {x : ℂ} {p : Point}

def roots (x : ℂ) (d : ℕ) : Finset ℂ :=
  (range d).image (x⁻¹^·)

theorem rep {i : ℕ} (x : ℂ) (hi : i<d) : x⁻¹^i∈roots x d :=
  mem_image_of_mem _ (mem_range.mpr hi)

theorem start (x : ℂ) (hd : 0<d) : 1∈roots x d := by
  simpa using rep x hd

theorem data (hd : 0<d) (hm : 0<m) (hx : x≠0) (hi : Infinite x) :
    ChartData (points x d m) O (Z x d) (roots x d) := by
  refine ⟨⟨external hx,origin ..,endpt ..,fun he => hi d hd he.symm⟩,start x hd,?_,?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    apply pow_mem
    simpa [O,W] using ratio_mem_heightGroup (origin x d m) (first x d hm)
  intro w hw t ht
  rcases cases hw with rfl|rfl|⟨j,_,_,rfl⟩
  · exact mem_union_left _ (by simpa [O] using ht)
  · exact mem_union_right _ (mem_image_of_mem _ ht)
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
  rw [mem_range] at hi
  change 1/x*x⁻¹^i∈_
  rw [one_div,←pow_succ']
  rcases Nat.lt_or_eq_of_le hi with h|h
  · exact mem_union_left _ (rep x h)
  apply mem_union_right
  exact mem_image.mpr ⟨1,start x hd,by rw [show i+1=d from h];simp [O,Z]⟩

theorem active (hd : 0<d) (hm : 0<m) (hx : x≠0) (hi : Infinite x) :
    Admissible (points x d m) := by
  refine ⟨external hx,⟨W x 1,first _ _ hm,O,origin ..,?_⟩,
    ⟨O,origin ..,Z x d,endpt ..,W x 1,first _ _ hm,?_⟩⟩
  · simpa [W,O] using hi
  simp [determinant,O,Z,W,sub_ne_zero.mpr (hi d hd).symm]


end Spectrum

end Strip

end Levels

end ComplexGap

end Directions.Critical
