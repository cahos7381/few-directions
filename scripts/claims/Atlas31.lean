/-
Few Directions Project. Apache-2.0.
-/
import Atlas31

noncomputable section
open Directions Directions.Critical Directions.Literal
open scoped Classical

namespace AtlasClient

theorem classification (P : Finset ℂ) (ho : Odd P.card)
    (hc : ¬Collinear ℝ (P : Set ℂ)) :
    (slopes P).card = P.card - 1 ↔ PolygonWithCenter P ∨ Bipencil P ∨
    ExponentialCross P ∨ Tricolumnar P ∨ ∃ Q ∈ sporadics, ∃ F : PlaneMap, P.image F = Q :=
  odd_by_slopes ho hc

theorem orbit_count :
    {A | ∃ P : Finset ℂ, Critical P ∧ ¬FourFamilies P ∧
      {Q | ∃ F : PlaneMap, P.image F = Q} = A}.ncard = 117 := sporadic_count

theorem grid_unique (P : Finset ℂ) (ho : Odd P.card) (hc : ¬Collinear ℝ (P : Set ℂ))
    (hn : 49 ≤ P.card) (hd : (slopes P).card=P.card-1) (hf : ¬FourFamilies P) :
    ∃ F : PlaneMap, P.image F=Seven.grid :=
  largest_sporadic ⟨hc,ho,(card_slopes P ▸ hd : (lines P).card=P.card-1).le⟩ hf hn

theorem fields (K : IntermediateField ℚ ℝ) :
    (sporadicClasses (fun P => ∃ F : PlaneMap,
      ∀ z ∈ P.image F, z.re ∈ K ∧ z.im ∈ K)).ncard =
      75 + (if Real.sqrt 2 ∈ K then 18 else 0) + (if Real.sqrt 3 ∈ K then 2 else 0) +
        (if Real.sqrt 5 ∈ K then 21 else 0) + (if ShortAsym.h ∈ K then 1 else 0) :=
  sporadic_coordinate_count K

theorem rational :
    (sporadicClasses (HasCoordinates (⊥ : IntermediateField ℚ ℝ))).ncard = 75 :=
  rational_coordinate_count

#print axioms classification
#print axioms orbit_count
#print axioms grid_unique
#print axioms fields
#print axioms rational

end AtlasClient

#print axioms Directions.Critical.odd_by_slopes
#print axioms Directions.Critical.sporadic_iff
#print axioms Directions.Critical.unique_sporadic
#print axioms Directions.Critical.sporadic_count
#print axioms Directions.Critical.sporadic_census
#print axioms Directions.Critical.largest_sporadic
#print axioms Directions.Critical.critical_asymmetric_iff
#print axioms Directions.Critical.critical_asymmetric_rational_iff
#print axioms Directions.Critical.sporadic_field_iff
#print axioms Directions.Critical.sporadic_field_count
#print axioms Directions.Critical.over_iff_coordinates
#print axioms Directions.Critical.sporadic_coordinate_count
#print axioms Directions.Critical.rational_coordinate_count
#print axioms Directions.Critical.Atlas.model_field
#print axioms Directions.Critical.ShortAsym.h_cubic
#print axioms Directions.Critical.ShortAsym.h_notMem_bot
#print axioms Directions.Critical.slopes_cutoff
#print axioms Directions.Critical.symmetry_by_slopes
