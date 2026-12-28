module

public import Directions.Reduction.BandGapRadiusNarrow

/-!
# The central sample is wide across the direction of an outlier
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical ComplexConjugate

namespace Directions

namespace BandGap

open Wiring Wiring.Sectors

variable {P S X Y T : Finset ℂ} {x y z p q u : ℂ}

/-- With transverse width over one half we retain three quarters of the core
by cutting it into two sets at transverse distance greater than one tenth. -/
theorem wide_cross (hg : General P) (hu : ‖u‖ = 1)
    (ha : x ∈ core P) (hb : y ∈ core P) (hw : 1/2 < det u y - det u x) :
    3/4 * ((core P).card:ℝ) ≤ ((codes P \ sectorLabels P u).card:ℝ) + 1 := by
  obtain ⟨X,hX,Y,hY,hxn,hyn,hc,hsep⟩ :=
    gap (a := 4) (g := 11/100) (l := det u x + 1/20) (by decide) (by norm_num)
      (core P) (det u) ⟨x, ha, by linarith⟩ ⟨y, hb, by norm_num; linarith⟩
  have hA := Subset.trans hX (core_subset P)
  have hB := Subset.trans hY (core_subset P)
  have hxy := Occupancy.bridge_lower hg hA hB hxn hyn
    (u := u) (fun p hp q hq => by linarith [hsep p hp q hq])
  have hsub : Third.crossCodes X Y ⊆ codes P \ sectorLabels P u := by
    intro d h
    obtain ⟨p,hp,q,hq,_,rfl⟩ := Third.mem_cross.mp h
    apply outside_cone hu (hA hp) (hB hq)
    have hl := norm_sub_le_of_le (mem_core.mp (hX hp)).2 (mem_core.mp (hY hq)).2
    rw [abs_sub_comm]
    linarith [le_abs_self (det u q - det u p), hsep p hp q hq]
  have hl : (X.card:ℝ) + Y.card ≤ ((codes P \ sectorLabels P u).card:ℝ) + 1 := by
    exact_mod_cast hxy.trans (Nat.add_le_add_right (card_le_card hsub) 1)
  norm_num at hc
  linarith

end BandGap

end Directions
