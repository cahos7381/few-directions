/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexGolden
public import Critical31.Spokes.CentrexSilver
public import Critical31.Spokes.CentrexAsymm

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

variable (C : IndexedSpokes)

theorem all_repeated_bound (hs : 3 ≤ C.s) (hd : ∀ i : ℤ, 1 < C.d i) :
    C.weight ≤ 20 := by
  by_contra! hw
  have ht := C.repeated_symmetric hs (by omega) ⟨0,hd 0⟩
  obtain ⟨q,hq⟩ := C.common_powers hd
  have hk (i : ℤ) : C.d i ≤ 4 := ((C.layers hs hd hq i).card_bound ht).1
  have hh := C.weight_le hk
  have hl : 6 ≤ C.s := by omega
  have L : C.Rate q := ⟨hl,ht,hd,hq⟩
  obtain ⟨U⟩ := C.plain_of_rate (by omega) ht hd hq L.golden_impossible L.silver_impossible
  exact U.impossible

/-- Large fans with any multiple spoke have a multiple-to-single transition
and are centrally symmetric. -/
theorem repeated_transition (hs : 3 ≤ C.s) (hw : 20 < C.weight)
    (hd : ∃ i : ℤ, 1 < C.d i) :
    C.T = 1 ∧ ∃ i : ℤ, 1 < C.d i ∧ C.d (i+1) = 1 := by
  refine ⟨C.repeated_symmetric hs (by omega) hd,C.mixed_start hd ?_⟩
  by_contra! hn
  exact hw.not_ge (C.all_repeated_bound hs (fun i => by have := C.d_pos i;have := hn i;omega))

end IndexedSpokes

end Directions.Critical
