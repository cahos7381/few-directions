module

public import Directions.NearMinimum.RimAngle

/-!
# The centre and the exceptional winding

A proper subgroup supplies an entire translated regular polygon.
For full order, a triple of powers witnesses that the centre is
not a vertex unless the arc is a literal half of the regular 2a-gon.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace EvenRim

open Pentagon Phase

variable {a k : ℕ} {d z : ℂ} {f : ℂ → Bool}

theorem general (ho : Odd a) (f : ℂ → Bool) : General (shape a f) :=
  general_insert_zero (boundary_unit ho f) (boundary_free ho f)

theorem centre_only (ho : Odd a) (hi : SingleInterior (shape a f) z) : z = 0 := by
  by_contra hn
  apply hi.not_vertex
  exact extreme_of_unit (fun t ht => (mem_insert.mp ht).elim (by rintro rfl; simp)
    (fun ht' => (boundary_unit ho f _ ht').le)) hi.1
    (boundary_unit ho f _ ((mem_insert.mp hi.1).resolve_left hn))

theorem Normal.full (hf : Normal a d f) (h : Step a d a) :
    (insert 0 (arc (-d) a) : Finset ℂ).image (multiplyBy d h.nz) = shape a f := by
  have he : (arc (-d) a).image (multiplyBy d h.nz) = core d a := rfl
  rw [image_insert,he,h.core_eq,shape,show multiplyBy d h.nz 0 = 0 by simp]
  congr 1
  apply image_congr
  intro x hx
  rw [pick,pick,hf.local_eq h hx]

theorem Normal.exclude (hf : Normal a d f) (ho : Odd a) (ha : 3 ≤ a)
    (hi : SingleInterior (shape a f) 0) : d ≠ exceptional a := by
  rintro rfl
  have h := step ho hf.top
  rw [special_order ho (by omega)] at h
  have hv := (vertex_iff (multiplyBy (exceptional a) h.nz)).mpr (special_vertex ha)
  rw [hf.full h,show multiplyBy (exceptional a) h.nz 0 = 0 by simp] at hv
  exact hi.not_vertex hv

theorem Normal.full_interior (hf : Normal a d f) (h : Step a d a) (ha : 5 ≤ a)
    (hne : d ≠ exceptional a) : SingleInterior (shape a f) 0 := by
  have hg := h.generator
  obtain ⟨i,hi,hr⟩ := negative_power ha hg (by
    rw [neg_im]; exact neg_lt_zero.mpr (mem_filter.mp h.top).2)
    (fun e => hne (by rw [exceptional,← e,neg_neg]))
  have hx : (-d)^i ∈ arc (-d) a := mem_arc.mpr ⟨i,by omega,rfl⟩
  have ht := winding_nonvertex (P := insert 0 (arc (-d) a)) (arc_unit hg h.odd.pos _ hx) hr
    (mem_insert_of_mem hx) (mem_insert_of_mem (mem_arc.mpr ⟨0,by omega,pow_zero _⟩))
    (mem_insert_of_mem (mem_arc.mpr ⟨i*2,by omega,pow_mul ..⟩))
  have hG := general h.odd f
  refine unit_single (boundary_unit h.odd f) hG ?_
  by_contra h'
  have hv := hG.vertex_of_not_interior (mem_insert_self ..) h' (hG.hull_interior
    (by rw [size h.odd];omega))
  apply ht
  rw [← vertex_iff (multiplyBy d h.nz),hf.full h,show multiplyBy d h.nz 0 = 0 by simp]
  exact hv

theorem Normal.polygon (hf : Normal a d f) (h : Step a d k) (hlt : k < a) :
    ∃ c : ℂ, c ≠ 0 ∧ layer k c ⊆ boundary a f := by
  obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
    (show (roots k).card < (roots a).card by rw [card_roots h.smallOdd.pos,card_roots h.odd.pos];exact hlt)
  refine ⟨pick f x,unit_ne (boundary_unit h.odd f _ (pick_mem f hx)),?_⟩
  intro t ht
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  have hxy := mul_mem_roots h.odd.pos hx (h.sub hy)
  have he : x^k = (x*y)^k := by rw [mul_pow,(mem_roots h.smallOdd.pos).mp hy,mul_one]
  have hs := hf.constant h hx hxy ((mem_roots h.smallOdd.pos).not.mp hx') he
  refine mem_image.mpr ⟨x*y,hxy,?_⟩
  simp only [pick,hs]
  split <;> simp

theorem Normal.interior (hf : Normal a d f) (ho : Odd a) (ha : 5 ≤ a)
    (hne : d ≠ exceptional a) : SingleInterior (shape a f) 0 := by
  have h := step ho hf.top
  rcases (Nat.le_of_dvd ho.pos h.dvd).eq_or_lt with he|hlt
  · rw [he] at h
    exact hf.full_interior h ha hne
  obtain ⟨c,hc,hs⟩ := hf.polygon h hlt
  let F := multiplyBy c hc
  have he : (roots (orderOf d)).image F ⊆ shape a f := hs.trans (subset_insert ..)
  have hi := centre_interior h.big (Subset.refl (roots (orderOf d)))
  have hi' := Set.mem_image_of_mem F hi
  rw [affine_interior_hull,show F 0 = 0 by simp [F]] at hi'
  exact unit_single (boundary_unit ho f) (general ho f)
    (interior_mono (convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.mpr he)) hi')

theorem Normal.valid (hf : Normal a d f) (ho : Odd a) (ha : 5 ≤ a)
    (hne : d ≠ exceptional a) :
    (shape a f).card = a+1 ∧ General (shape a f) ∧ SingleInterior (shape a f) 0 ∧
      CentredEllipse (shape a f) 0 ∧ (lines (shape a f)).card + 2 = 2*a := by
  refine ⟨size ho f,general ho f,hf.interior ho ha hne,?_,hf.directions ho⟩
  refine ⟨AffineEquiv.refl _ _,rfl,?_⟩
  intro x hx hn
  exact boundary_unit ho f _ ((mem_insert.mp hx).resolve_left hn)

end EvenRim

end Directions
