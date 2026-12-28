module

public import Directions.Reduction.UngarPacking

/-!
# Ungar's direction bound without any collinearity restriction
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Ungar

open scoped Classical
open Wiring Grid
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d : ℝ}
  {m n k i j l r s h : ℕ} {f g : ℂ → ℕ} {E : Finset ℕ}

theorem nondegenerate (hn : ¬Collinear ℝ (P : Set ℂ)) (F : PlaneMap) :
    ¬Collinear ℝ (↑(P.image F) : Set ℂ) := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,_,ht,_⟩ := Occupancy.heavy_triangle hn (fun _ => 0)
  intro hc
  have h : Collinear ℝ ({F x,F y,F z} : Set ℂ) :=
    hc.subset (Set.insert_subset (mem_image_of_mem F hx) (Set.insert_subset
      (mem_image_of_mem F hy) (Set.singleton_subset_iff.mpr (mem_image_of_mem F hz))))
  rw [collinear_iff_code (F.injective.ne hxy) (F.injective.ne hxz),
    code_affine_iff F hxy.symm hxz.symm,←collinear_iff_code hxy hxz,
    collinear_iff_turn hxy hxz] at h
  exact ht h

theorem even (hn : ¬Collinear ℝ (P : Set ℂ)) (hh : P.card = 2*h) :
    P.card ≤ (codes P).card := by
  obtain ⟨F,hF⟩ := shear_separates P
  have hs : sep (P.image F) := hF
  have he := hs.even (h:=h) (by rw [card_image_of_injective _ F.injective,hh]) (nondegenerate hn F)
  rwa [card_image_of_injective _ F.injective,card_codes_affine] at he

theorem direction (hn : ¬Collinear ℝ (P : Set ℂ)) : 2*(P.card/2) ≤ (codes P).card := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,ht,_⟩ := Occupancy.heavy_triangle hn (fun _ => 0)
  by_cases hs : P.card ≤ 3
  · have he : code (y-x) ≠ code (z-x) := fun h => ht ((collinear_iff_turn hxy hxz).mp
      ((collinear_iff_code hxy hxz).mpr h))
    have hc := one_lt_card.mpr ⟨_,code_sub_mem hy hx hxy.symm,_,code_sub_mem hz hx hxz.symm,he⟩
    omega
  have hS : ({x,y,z} : Finset ℂ) ⊆ P :=
    insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have hT : ({x,y,z} : Finset ℂ).card = 3 := by
    rw [card_insert_of_notMem (by simp [hxy,hxz]),card_pair hyz]
  obtain ⟨A,ha,hb,hc⟩ := exists_subsuperset_card_eq hS
    (show ({x,y,z} : Finset ℂ).card ≤ 2*(P.card/2) by omega) (by omega)
  have hn' : ¬Collinear ℝ (A : Set ℂ) := by
    intro hu
    apply ht
    apply (collinear_iff_turn hxy hxz).mp
    simpa only [coe_insert,coe_singleton] using hu.subset (coe_subset.mpr ha)
  exact hc.ge.trans ((even hn' hc).trans (card_le_card (codes_mono hb)))

theorem ordinary (P : Finset ℂ) : Occupancy.unweighted P := by
  intro V _ hv
  have := direction hv
  omega

theorem weighted (hn : ¬Collinear ℝ (P : Set ℂ)) {w M : ℂ → ℕ} (hm : Occupancy.capacity P w M) :
    8*(∑ x∈P, w x) ≤ 5*(∑ d∈codes P, M d) :=
  Occupancy.weighted hn (ordinary P) hm

end Ungar

end Directions
