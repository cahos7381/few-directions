/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDRealCosts

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! Exact Cartesian slope count for the real template. -/

open RealModel

namespace Reals

variable {d : ℕ} {q : ℝ} {v : Fin d → ℝ} {A : Finset ℝ}

def hull (A : Finset ℝ) (q : ℝ) (v : Fin d → ℝ) := Tables.hull A q (steps v)

def extras (q : ℝ) (v : Fin d → ℝ) := (steps v).image fun b => q*b/(q-1)

theorem hull_cast (A : Finset ℝ) (q : ℝ) (v : Fin d → ℝ) :
    (hull A q v).image Complex.ofReal=SharpD.hull (A.image Complex.ofReal) q (lift v) := by
  have hh := Tables.hull_map A (steps v) Complex.ofReal_add (Complex.ofReal_mul q)
  rw [steps_cast] at hh
  exact hh

theorem extras_cast (q : ℝ) (v : Fin d → ℝ) :
    (extras q v).image Complex.ofReal=SharpD.extras q (lift v) := by
  rw [extras,SharpD.extras,←steps_cast,image_image,image_image]
  simp [Function.comp_def]

theorem direction_count (hk : 2≤A.card) (hq : q≠0) (hn : q≠1) (v : Fin d → ℝ) :
    (Cartesian.slopes (Cartesian.scene A (template q v))).card =
      (hull A q v ∪ extras q v).card+1 := by
  have hk' : 2≤(A.image Complex.ofReal).card := by
    rw [card_image_of_injective _ Complex.ofReal_injective]
    exact hk
  have he := SharpD.direction_eq hk' (by exact_mod_cast hq : (q:ℂ)≠0)
    (by exact_mod_cast hn : (q:ℂ)≠1) (lift v)
  rw [←Cartesian.slopes_card,Cartesian.scene_eq,template_cast,he,labels,
    card_insert_of_notMem (by simp),card_image_of_injective _ (Option.some_injective _),
    ←hull_cast,←extras_cast,←image_union,card_image_of_injective _ Complex.ofReal_injective]

theorem price_bounds (hk : 2≤A.card) (hq : q≠0) (hn : q≠1) (v : Fin d → ℝ) :
    joint A q v ≤ Cartesian.excess A (template q v) ∧
      Cartesian.excess A (template q v) ≤ joint A q v+(d+1) := by
  have hk' : 2≤(A.image Complex.ofReal).card := by
    rw [card_image_of_injective _ Complex.ofReal_injective]
    exact hk
  rw [Cartesian.excess_eq,template_cast,←(lift_costs A q v).1]
  exact SharpD.price_bounds hk' (by exact_mod_cast hq) (by exact_mod_cast hn) _

end Reals

end Directions.Critical.ComplexGap.SharpD
