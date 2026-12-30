module

public import Addenda.Limits.ParcelLimit

/-!
# Cross directions over complex numbers and noncollision in a separated chart
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Topology
open Filter Parcel Gauge
variable {ι α : Type} {F : Filter α} {S : Finset ι} {x y z : ι → ℂ}
  {w g : α → ι → ℂ} {E : Finset ℂ}

theorem jamison_cross_test (h : Clean S x y) (hc : covers S x y z E)
    (hd : diff S x z≠0) : S.card ≤ E.card+1 := h.cross hc hd

theorem jamison_cross_limit (h : Approach S w z F) (hh : holds S z) :
    ∀ᶠ a in F, ∀ y : ι → ℂ, Clean S (w a) y →
      ∀ E, covers S (w a) y z E → S.card ≤ E.card+1 :=
  h.across hh

theorem jamison_limit_chart (hc : Chart S x y) (hx : follows S w x F) (hy : follows S g y F)
    (hp : ∀ᶠ a in F, Clean S (w a) (g a))
    (hm : ∃ᶠ a in F, 2*(dirs S (w a) (g a)).card+2 < 3*S.card) :
    Set.InjOn x ↑S :=
  no_collision hc hx hy hp hm

end Directions
