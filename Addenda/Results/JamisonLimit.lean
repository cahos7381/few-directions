module

public import Addenda.Angles.AtlasGeneric

/-!
# No collisions in any noncollinear complex affine limit
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Topology
open Filter Parcel Gauge Atlas
variable {ι α : Type} [Countable α] {F : Filter α} {S : Finset ι}
  {x y : ι → ℂ} {w g : α → ι → ℂ}

theorem jamison_complex_limit (hc : spans S x y)
    (hx : follows S w x F) (hy : follows S g y F)
    (hp : ∀ᶠ a in F, Proper S (w a) (g a))
    (hm : ∃ᶠ a in F, 2*(rays S (w a) (g a)).card+2 < 3*S.card) :
    separate S x y :=
  Atlas.limit hc hx hy hp hm

theorem jamison_complex_collision (hc : spans S x y)
    (hx : follows S w x F) (hy : follows S g y F)
    (hp : ∀ᶠ a in F, Proper S (w a) (g a))
    (he : ¬separate S x y) :
    ∀ᶠ a in F, 3*S.card ≤ 2*(rays S (w a) (g a)).card+2 := by
  have hh : ¬∃ᶠ a in F, 2*(rays S (w a) (g a)).card+2 < 3*S.card :=
    fun h => he (Atlas.limit hc hx hy hp h)
  simpa only [not_frequently,not_lt] using hh

end Directions
