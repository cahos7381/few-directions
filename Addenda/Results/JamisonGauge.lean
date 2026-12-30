module

public import Addenda.Limits.GaugeSingle

/-!
# Complex weighted directions and the obstruction to collisions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Gauge
variable {ι : Type} {S : Finset ι} {x y : ι → ℂ} {D : Finset ℂ}
  {M : ℂ → ℕ} {F : ℂ → Finset ℂ} {m : ℕ}

theorem jamison_complex_weights (hc : Chart S x y) (hm : capacity S x y M) :
    2*S.card ≤ ∑ d∈dirs S x y, M d :=
  Gauge.weighted hc hm

theorem jamison_complex_fan (hc : Chart S x y) (hm : capacity S x y M)
    (hb : (∑ d∈dirs S x y, M d) ≤ m+(dirs S x y).card)
    (hs : 2*m+2 < 3*S.card) : Set.InjOn x ↑S :=
  hc.single hm hb hs

theorem jamison_complex_singletons (hc : Chart S x y)
    (hr : capacity S x y (fun d => (F d).card + 1))
    (hd : (↑(dirs S x y) : Set ℂ).PairwiseDisjoint F)
    (hf : ∀ d∈dirs S x y, F d ⊆ D)
    (hs : 2*D.card+2 < 3*S.card) : Set.InjOn x ↑S :=
  hc.grouped hr hd hf hs

theorem jamison_complex_lower (hc : Chart S x y)
    (hg : ∀ i∈S, ∀ j∈S, ∀ k∈S, i≠j → i≠k → j≠k → wedge x y i j k ≠ 0) :
    S.card ≤ (dirs S x y).card :=
  Gauge.dirs_bound hc hg

end Directions
