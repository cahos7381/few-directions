module

public import Lift30.Background.Groups.SpanOrders

/-!
# Quadratic all-host spectrum from distinct-summand bases
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Turn.Run Turn.Full Turn.Rim Turn.Neck

theorem jamison_six_over_twenty_three (hn : 66≤n) (hl : 2*n≤m+3)
    (hu : 23*(m+198)≤6*(n+2)^2) :
    ∃ A : Finset ℕ, FullModel A n m ((n+1)/23) ∧
      ∀ {N : ℕ} {g : ℂ}, IsPrimitiveRoot g N → m≤N →
        A.image (g^·)⊆roots N ∧ arc g ((n+1)/23)⊆A.image (g^·) ∧
        (A.image (g^·)).card=n ∧ products (A.image (g^·))=shift g (arc g m) ∧
        (lines (A.image (g^·))).card=m ∧ ExactOrder (A.image (g^·)) N := by
  obtain ⟨A,f⟩ := Join.realize hn hl (Join.smooth hn hu)
  exact ⟨A,f,fun hg h => f.universal (by omega) (by omega) hg h⟩

theorem jamison_universal_orders (hn : 66≤n) (hp : 0<N) (hl : 2*n≤m+3)
    (hu : 23*(m+198)≤6*(n+2)^2) :
    (∃ S : Finset ℂ, S.card=n ∧ (lines S).card=m ∧ ExactOrder S N) ↔ m≤N :=
  Join.all_orders hn hl (Join.smooth hn hu) hp

theorem jamison_universal_refined (hn : 66≤n) (hp : 0<N) (hl : 2*n≤m+3)
    (hu : Join.Fits n m) :
    (∃ S : Finset ℂ, S.card=n ∧ (lines S).card=m ∧ ExactOrder S N) ↔ m≤N :=
  Join.all_orders hn hl hu hp

theorem jamison_universal_run (hn : 66≤n) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hl : 2*n≤m+3) (hu : Join.Fits n m) (hk : k≤(n+1)/23) :
    Run.Has g N n m k ↔ m≤N :=
  Join.all_runs hn hl hu hp hg hk

end Directions
