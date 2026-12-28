module

public import Directions.Reduction.OccupancyBlockSharp
public import Directions.JamisonOccupancy

/-!
# Occupancy of nested hulls and separated clusters
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical
open Occupancy

variable {P V S : Finset ℂ} {C : ℂ → Finset ℂ} {w M : ℂ → ℕ}

theorem jamison_growth (hg : General P) (hs : S ⊆ P) (ht : V ⊆ S) (hn : 3 ≤ V.card) :
    (inner P S).card ≤ (inner P V).card + (S.card - V.card) * (((lines P).card-P.card)/2) :=
  growth hg hs ht hn

theorem jamison_six_exact (hg : General P) (hn : (P \ innerPoints P).card = 6)
    (hm : 2*(lines P).card + 3 < 3*P.card) (hs : V ⊆ P \ innerPoints P)
    (hv : V.card = 3) (hr : P.card % 4 = 2) :
    4*(inner P V).card + 6 = P.card :=
  hex_exact hg hn hm hs hv hr

theorem jamison_across (hg : General P) (hs : V ⊆ P) (ht : S ⊆ P)
    (hv : V.Nonempty) (hw : S.Nonempty)
    (hd : Disjoint (convexHull ℝ (V : Set ℂ)) (convexHull ℝ (S : Set ℂ))) :
    V.card + S.card ≤ (Third.crossCodes V S).card + 1 :=
  across hg hs ht hv hw hd

theorem jamison_weight_general (hg : General V) (hn : 3 ≤ V.card) (hm : capacity V w M) :
    2*(∑ x∈V, w x) ≤ ∑ d∈codes V, M d :=
  weighted_general hg hn hm

theorem jamison_block_cover (hg : General P) (hv : General V) (hn : 3 ≤ V.card)
    (hs : ∀ x∈V, C x ⊆ P) (hc : ∀ x∈V, (C x).Nonempty)
    (hd : ∀ x∈V, ∀ y∈V, x ≠ y →
      Disjoint (convexHull ℝ (C x : Set ℂ)) (convexHull ℝ (C y : Set ℂ)))
    (ha : apart V C) (he : P ⊆ V.biUnion C) (hm : 2*(lines P).card+3 < 3*P.card) :
    2*P.card ≤ (lines P).card + (lines V).card ∧
    P.card+4 ≤ 2*(lines V).card ∧ P.card + V.card + 4 ≤ V.card^2 := by
  have h := block_cover hg hv hn hs hc hd ha he
  exact ⟨h,by omega,block_sharp hg hv hn hs hc hd ha he hm⟩

end Directions
