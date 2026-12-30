module

public import Lift30.Background.Supports.RootLatticesTwelve

/-!
# Complete labelled counts for translation subgroups
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover Multiplicative
variable {r p : ℕ} {L : AddSubgroup (Grid r)} {K : Type*} [AddCommGroup K]
  {W : Type*} [AddCommGroup W] {v : Grid r} {i j : Fin r}
def subtiles (r : ℕ) := {L : AddSubgroup (Grid r) | Tiling L}

theorem count1 : subtiles 1={evenGrid 1} := by
  ext L
  change Tiling L ↔ L=evenGrid 1
  constructor
  · intro h
    apply le_antisymm h.sub
    intro v hv
    obtain ⟨b,⟨hb,hm⟩,-⟩ := h.rep v hv
    have hu : (0:Grid 1)∈tile 1 := (tile_iff (by decide)).mpr (Or.inl rfl)
    have hh : tile 1={0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu)
      (by rw [tile_size (by decide : 0<1),card_singleton])).symm
    rw [hh,mem_singleton] at hb
    rwa [hb,sub_zero] at hm
  rintro rfl
  exact single

theorem count2 : subtiles 2=↑(rows2.image (fun a => lattice (weigh2 a))) := by
  ext L
  rw [mem_coe,mem_image]
  exact tiling2.trans (exists_congr fun _ => and_congr_right' eq_comm)

theorem count3 : subtiles 3=↑(rows3.image (fun a => lattice (weigh3 a))) := by
  ext L
  rw [mem_coe,mem_image]
  exact tiling3.trans (exists_congr fun _ => and_congr_right' eq_comm)

theorem count4 : subtiles 4=↑(univ.image (fun a => lattice (weigh4 a))) := by
  ext L
  rw [mem_coe,mem_image]
  simp only [mem_univ,true_and]
  exact tiling4.trans (exists_congr fun _ => eq_comm)

def total (r : ℕ) :=
  if r=1 then 1 else if r=2 then 2 else if r=3 then 8 else if r=4 then 12 else (0:ℕ)

theorem census (hr : 0<r) : (subtiles r).Finite ∧ (subtiles r).ncard=total r := by
  by_cases h : r≤4
  · interval_cases r
    · rw [count1,Set.ncard_singleton]
      exact ⟨Set.finite_singleton _,rfl⟩
    · rw [count2,Set.ncard_coe_finset,card_image_of_injective _ lattice2_inj,rows2_size]
      exact ⟨finite_toSet _,rfl⟩
    · rw [count3,Set.ncard_coe_finset,card_image_of_injective _ lattice3_inj,rows3_size]
      exact ⟨finite_toSet _,rfl⟩
    rw [count4,Set.ncard_coe_finset,card_image_of_injective _ lattice4_inj,card_univ]
    exact ⟨finite_toSet _,by simp [Index4,total]⟩
  have he : subtiles r=∅ := Set.eq_empty_of_forall_notMem fun L hL =>
    h ((spectrum hr).mp ⟨L,hL⟩)
  rw [he,Set.ncard_empty]
  refine ⟨Set.finite_empty,?_⟩
  unfold total
  split_ifs <;> omega

end Shell

end Directions
