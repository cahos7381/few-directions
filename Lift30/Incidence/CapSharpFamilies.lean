/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapSharpPacked

/-!
# Tangent and six-chord packings
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.CapSharp

open LinearBound
variable {h k d B n a m : ℕ} {p : ℂ} {P Q A Y : Finset ℂ}

theorem tangent_seed (hh : 8 ≤ h) (he : Even h) : ∃ p, Seed h p 2 2 := by
  let u := Twin.pole h 1
  have hv : Twin.Valid h u := Twin.Admissible.valid (h := h) (r := 1)
    ⟨⟨by decide,by omega⟩,he,by decide,by omega⟩
  have v : Wheel.Valid h u := ⟨hh,he,hv.nz,hv.off,hv.axis⟩
  refine ⟨u,v,LineBound.of_general hv.general,(LineBound.of_general hv.general).insert_point 0,
    ?_,le_rfl⟩
  change (lines (insert 0 (Trim.figure (roots h) u))).card+2 ≤ 2*h
  rw [card_lines,center_codes v.symmetric v.nonzero,←card_lines]
  change (lines (Twin.config h u)).card+2 ≤ 2*h
  have hc := hv.direction_count
  rw [hv.card] at hc
  omega

theorem six_seed (hm : 0 < m) (ho : Odd m) : ∃ p, Seed (30*m) p 3 12 := by
  let z := Apex.edge 30
  have hz : IsPrimitiveRoot z 30 := Apex.edge_root (by decide)
  have v := Wheel.Six.valid hz hm
  have hb := Wheel.Six.three hz ho
  refine ⟨_,v,hb.mono (subset_insert ..),hb,?_,by decide⟩
  have := v.count
  have := Wheel.Six.count_ends hz hm
  omega

theorem tangent_pack (hh : 8 ≤ h) (he : Even h) (hk : 30*k ≤ h) :
    ∃ P, Packed P h k 2 2 := by
  obtain ⟨_,g⟩ := tangent_seed hh he
  exact g.pack hk

theorem six_pack (hm : 0 < m) (ho : Odd m) (hk : k ≤ m) :
    ∃ P, Packed P (30*m) k 3 12 := by
  obtain ⟨_,g⟩ := six_seed hm ho
  exact g.pack (by omega)

end Directions.BandGap.Lift.CapSharp
