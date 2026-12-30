module

public import Lift30.Background.Supports.RootTileWeights

/-!
# Tilings in the small dimensions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover
open Multiplicative
variable {r : ℕ}
def two : Fin 2 → ZMod 5 := ![1,2]
def three : Fin 3 → ZMod 13 := ![1,3,4]
def four : Fin 4 → ZMod 5 × ZMod 5 := ![(1,0),(2,0),(0,1),(0,2)]

theorem single : Tiling (evenGrid 1) := by
  have hv : (0:Grid 1)∈tile 1 := (tile_iff (by decide)).mpr (Or.inl rfl)
  have hh : tile 1={0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv)
    (by rw [tile_size (by decide : 0<1),card_singleton])).symm
  refine ⟨le_rfl,?_⟩
  intro v hm
  refine ⟨0,⟨hv,by rwa [sub_zero]⟩,?_⟩
  intro b hb
  exact mem_singleton.mp (hh ▸ hb.1)

theorem plane : Tiling (lattice two) := by
  apply builds (by decide)
  · rw [ZMod.card]
  rw [ZMod.card]
  decide +kernel

theorem space : Tiling (lattice three) := by
  apply builds (by decide)
  · rw [ZMod.card]
  rw [ZMod.card]
  decide +kernel

theorem rank_four : Tiling (lattice four) := by
  apply builds (by decide)
  · rw [Fintype.card_prod,ZMod.card]
  rw [Fintype.card_prod,ZMod.card]
  decide +kernel

theorem spectrum (hr : 0<r) : (∃ L : AddSubgroup (Grid r), Tiling L) ↔ r≤4 := by
  constructor
  · rintro ⟨L,h⟩
    by_contra! hn
    have := (h.bound hn.le).1
    omega
  intro hn
  interval_cases r
  · exact ⟨_,single⟩
  · exact ⟨_,plane⟩
  · exact ⟨_,space⟩
  exact ⟨_,rank_four⟩

end Shell

end Directions
