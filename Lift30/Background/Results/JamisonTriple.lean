module

public import Lift30.Background.Supports.TripodBand

/-!
# Three vertices outside a consecutive block, including all boundary orders
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Turn.Three
variable {t a b c : ℕ}

theorem jamison_three_free (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) (hl : 2*t+3≤m) :
    Run.Has g N (t+3) m t ↔
    m≤N ∧ (m≤5*t-3 ∨ m=5*t-2 ∧ (t=3 ∨ 5*t-1≤N) ∨
      m=5*t-1 ∧ 5*t+1≤N ∨ m=5*t ∧ 7*t-2≤N) :=
  Three.three_iff ht hp hg hl

theorem jamison_three_free_threshold (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    Run.Has g N (t+3) (5*t) t ↔ 7*t-2≤N :=
  Three.threshold ht hp hg

theorem jamison_three_free_formula (hf : Three.Frame N t a b c) (hg : IsPrimitiveRoot g N) :
    (lines (Three.sample g t a b c)).card+Three.defect N t a b c=5*t :=
  hf.score hg

theorem jamison_extended_band (hn : 6≤n) (ht : 2≤t) (hs : t≤n) (hp : 0<N)
    (hg : IsPrimitiveRoot g N) (hl : 2*n≤m+3) (hu : m+18≤5*n) :
    Run.Has g N n m t ↔ m≤N ∧ m+(t-2).choose 2≤n.choose 2 ∧
      (t+2=n → m+10=4*n → 5*n≤N+14) :=
  Three.extended hn ht hs hp hg hl hu

theorem jamison_extended_orders (hn : 6≤n) (hp : 0<N) (hl : 2*n≤m+3) (hu : m+18≤5*n) :
    (∃ S : Finset ℂ, S.card=n ∧ (lines S).card=m ∧ ExactOrder S N) ↔ m≤N :=
  Three.extended_order hn hp hl hu

end Directions
