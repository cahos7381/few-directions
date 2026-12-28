module

public import Directions.Conic.WireExtend

/-!
# Deleting one polygon vertex keeps the direction set unchanged
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

open LinearBound
variable {h : ℕ} {F : PlaneMap}

theorem Seed.unit (hA : Seed A F h) (hh : 0<h) (hx : x∈A) : ‖F.symm x‖=1 := by
  rw [hA.image] at hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [AffineEquiv.symm_apply_apply]
  exact roots_unit hh hy

theorem Seed.dense (hA : Seed A F h) (hh : 0<h) (hv : V⊆A) (hl : h+2<2*V.card) :
    codes V=codes A := by
  have hs : V.image F.symm⊆roots h := by
    have h₁ := image_mono F.symm hv
    rwa [hA.image,image_affine_symm] at h₁
  have hd := (dense_polygon hh hl hs).2.1
  apply eq_of_subset_of_card_le (codes_mono hv)
  rw [←card_lines,←card_lines,hA.dirs,hd]

theorem Grown.erase (hP : Grown A P h k) (hA : Seed A F h) (hh : 6≤h)
    (hx : x∈A) : codes (P.erase x)=codes P := by
  have hd := hA.dense (by omega) (erase_subset x A)
    (by have := card_erase_add_one hx;rw [hA.size] at this;omega)
  have hu : x≠0 := fun e => hA.nz (e ▸ hx)
  have hs := erase_subset x P
  have hf (y) (hy : y∈P) (hne : x≠y) : code (x-y)∈codes (P.erase x) := by
    by_cases he : -y=x
    · have hy' : y∈A := by simpa [←he] using hA.symm _ hx
      have hh' := code_sub_mem hx hy' hne
      rw [←hd] at hh'
      exact codes_mono (erase_subset_erase _ hP.sub) hh'
    have ht : -x∈P.erase x := mem_erase.mpr
      ⟨fun e => hu (neg_eq_self.mp e),hP.symm _ (hP.sub hx)⟩
    have hy' : -y∈P.erase x := mem_erase.mpr ⟨he,hP.symm _ hy⟩
    have := code_sub_mem ht hy' (neg_inj.not.mpr hne)
    rwa [neg_sub_neg,code_sub_swap] at this
  refine Subset.antisymm (codes_mono hs) ?_
  intro d hd'
  obtain ⟨a,ha,b,hb,hab,rfl⟩ := mem_codes.mp hd'
  by_cases he : a=x
  · subst a;exact hf _ hb hab
  by_cases he' : b=x
  · subst b;rw [code_sub_swap];exact hf _ ha hab.symm
  exact code_sub_mem (mem_erase.mpr ⟨he,ha⟩) (mem_erase.mpr ⟨he',hb⟩) hab

end Local

end Wiring

end Directions
