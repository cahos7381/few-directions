module

public import Addenda.Configurations.LiveTableDichotomy

/-!
# A finite or continuum dichotomy for a single labelled elliptic sweep
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Ranging Cardinal

theorem jamison_finite_sweeps (hn : 5≤P.card) :
    (Ranging.realizations P).Finite ↔
      ∀ U D,Copy.Trace P U D → OnEllipse (P.image U) →
        ∃ N,0<N ∧ N≤2^(P.card-1) ∧ FitsOrder (P.image U) N := by
  rw [Ranging.finite_iff hn]
  unfold limited short AngleRay.tinyCost
  exact forall_congr' (fun U => forall_congr' (fun D => forall_congr' (fun h => by
    rw [card_image_of_injOn h.inj])))

theorem jamison_sweep_size (hn : 5≤P.card) :
    (Ranging.realizations P).Infinite ↔
      Cardinal.mk (escaping P)=𝔠 ∧ Cardinal.mk (Ranging.realizations P)=𝔠 :=
  Ranging.infinite_iff hn

theorem jamison_sweep_escape (hn : 5≤P.card) :
    (escaping P).Nonempty ↔ (Ranging.realizations P).Infinite :=
  (Ranging.escaping_iff hn).trans (Ranging.infinite_iff hn).symm

theorem jamison_sweep_large (he : OnEllipse P) (hx : Set.InjOn Complex.re ↑P)
    (hn : 5≤P.card) (h : ∀ N,0<N → N≤2^(P.card-1) → ¬FitsOrder P N) :
    Cardinal.mk (escaping P)=𝔠 ∧ Cardinal.mk (Ranging.realizations P)=𝔠 :=
  Ranging.size he hx hn (by rintro ⟨N,hN,hb,hf⟩;exact h N hN hb hf)

end Directions
