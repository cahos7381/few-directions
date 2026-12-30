module

public import Addenda.Configurations.WitnessAll
public import Addenda.Configurations.OrderWheel

/-!
# Thirteen common directions from an unrestricted set of roots of unity
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Directions.Torsion PolygonTest Conductor

/-- An explicit lower example, including the count over all roots of unity. -/
theorem direction_fan_thirteen {z : ℂ} (hz : IsPrimitiveRoot z 120) :
    let p := (z^28+z^32)/(z^7+z^53)
    let q := (z^25+z^35)/(z^7+z^53)
    p ≠ 0 ∧ q ≠ 0 ∧ ‖p‖ ≠ 1 ∧ ‖q‖ ≠ 1 ∧ p^2 ≠ q^2 ∧
    (((roots 120) ×ˢ (roots 120)).filter
      fun xy => fan p xy.1 = fan q xy.2).card = 22 ∧
    ((roots 120).image (fan p) ∩ (roots 120).image (fan q)).card = 13 ∧
    (wheel 1 p ∩ wheel 1 q).Finite ∧ (wheel 1 p ∩ wheel 1 q).ncard = 13 := by
  have hw := wheel_count (by decide : 0 < 120) (p_off hz) (q_off hz) (full hz)
  exact ⟨eye28 hz,eye25 hz,p_off hz,q_off hz,apart hz,ordered_count hz,
    PolygonTest.count hz,hw.1,hw.2.trans (PolygonTest.count hz)⟩

theorem direction_fan_lower :
    ∃ p q : ℂ, p ≠ 0 ∧ q ≠ 0 ∧ ‖p‖ ≠ 1 ∧ ‖q‖ ≠ 1 ∧ p^2 ≠ q^2 ∧
      (wheel 1 p ∩ wheel 1 q).Finite ∧ (wheel 1 p ∩ wheel 1 q).ncard = 13 := by
  obtain ⟨hp,hq,ho,ho',hd,_,_,h⟩ :=
    direction_fan_thirteen (Apex.edge_root (by decide : 0 < 120))
  exact ⟨_,_,hp,hq,ho,ho',hd,h⟩

end Directions
