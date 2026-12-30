module

public import Lift30.Background.Rigidity.ShellProjectionPlane

/-!
# Combining all dimensions and transferring the exact census to arbitrary translates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
open Multiplicative
variable {G : Type*} [AddCommGroup G] {A B : Finset G} {x y z a b c : G}
  {n k l p i j N r : ℕ} {C : Set (Grid r)} {D : Set (Space r p)}
theorem first_closed {C : Set (Grid 1)} (hc : fills C) : closedThree C := by
  have hu : (0:Grid 1)∈tile 1 := (tile_iff (by decide)).mpr (Or.inl rfl)
  have hh : tile 1={0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu)
    (by rw [tile_size (by decide : 0<1),card_singleton])).symm
  intro x hx y hy z hz
  obtain ⟨t,⟨ht,hm⟩,-⟩ := (fill_iff.mp hc).2 _
    ((evenGrid 1).add_mem ((evenGrid 1).sub_mem (hc.1 hx) (hc.1 hy)) (hc.1 hz))
  rw [hh,mem_singleton] at ht
  rwa [ht,sub_zero] at hm

theorem third_affine {C : Set (Grid 3)} (hc : fills C) : C∈affineTilers 3 := by
  apply closed_shifted hc
  apply fills_closed (by decide) hc
  exact plane_closed (projection (by decide) hc)

theorem all_affine (hr : 0<r) (hc : fills C) : C∈affineTilers r := by
  have hu := (jamison_root_translations hr).mp ⟨C,hc⟩
  interval_cases r
  · exact closed_shifted hc (first_closed hc)
  · exact five_affine (Or.inl rfl) hc
  · exact third_affine hc
  exact five_affine (Or.inr rfl) hc

theorem identification (hr : 0<r) : solutions r=affineTilers r := by
  ext C
  exact ⟨all_affine hr,fun h => h.1⟩

theorem full_census (hr : 0<r) :
    (solutions r).Finite ∧ (solutions r).ncard=
      if r=1 then 1 else if r=2 then 10 else if r=3 then 104 else if r=4 then 300 else 0 := by
  rw [identification hr]
  refine ⟨(affine_count hr).1,?_⟩
  rw [(affine_count hr).2]
  by_cases ht : r≤4
  · interval_cases r <;> decide
  simp [Shell.total,show r≠1 by omega,show r≠2 by omega,show r≠3 by omega,show r≠4 by omega]

end Shell.Flow

end Directions
