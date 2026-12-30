module

public import Addenda.Results.RadiusExact

/-!
# A count of directions, including finiteness
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Radius

open Conductor Directions.Torsion
open scoped Classical

variable {x y z u v w a b c p q r s : ℂ} {n h l k : ℕ} {j : ℚ}

theorem High.axis_ne (H : High z l) (hz : torsion z) :
    ray (1+1+z) ≠ ray 1 ∧ ray (z+1+z) ≠ ray 1 := by
  have aux (x : ℂ) (hx : ‖x‖ = 1) {r : ℚ} (hr : Regular r)
      (he : code (x+1+z) = code (z+r)) : ray (x+1+z) ≠ ray 1 := by
    rw [(ray_eq_iff (H.nonzero hz.norm hx) (hr.nz hz.norm)).mpr he]
    exact H.second_ray hz.norm hr
  exact ⟨aux 1 norm_one twice (first_code _),aux z hz.norm half (last_code _)⟩

theorem High.count (H : High z l) (hz : torsion z) (J : Regular j) :
    let S := wheel 1 (-(1+z)) ∩ wheel 1 (-j)
    S.Finite ∧ S.ncard = if j = 2 ∨ j = -2 ∨ j = 1/2 ∨ j = -(1/2) then 2 else 1 := by
  let S := wheel 1 (-(1+z)) ∩ wheel 1 (-j)
  change S.Finite ∧ S.ncard = _
  rcases H.axis_ne hz with ⟨h₂,h₁⟩
  by_cases ht : j = 2 ∨ j = -2
  · have ht' : ¬ (j = 1/2 ∨ j = -(1/2)) := by rcases ht with rfl|rfl <;> norm_num
    have he : S = {ray 1, ray (1+1+z)} := by
      ext L
      rw [show L ∈ S ↔ _ from H.mem hz J]
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    rw [he,Set.ncard_pair h₂.symm,ite_eq_left (ht.imp_right Or.inl)]
    exact ⟨Set.finite_singleton _ |>.insert _,rfl⟩
  by_cases hs : j = 1/2 ∨ j = -(1/2)
  · have he : S = {ray 1, ray (z+1+z)} := by
      ext L
      rw [show L ∈ S ↔ _ from H.mem hz J]
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      tauto
    rw [he,Set.ncard_pair h₁.symm,ite_eq_left (Or.inr (Or.inr hs))]
    exact ⟨(Set.finite_singleton _).insert _,rfl⟩
  have he : S = {ray 1} := by
    ext L
    rw [show L ∈ S ↔ _ from H.mem hz J]
    rw [Set.mem_singleton_iff]
    tauto
  rw [he,Set.ncard_singleton,ite_eq_right (by tauto)]
  exact ⟨Set.finite_singleton _,rfl⟩

end Radius

end Directions
