module

public import Lift30.Background.Supports.StrideTail

/-!
# Direction counts with prescribed consecutive vertices and large exact orders
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}


open Turn.Run

/-- The criterion holds for an arbitrary primitive step, in particular the
standard step exp(2πi/N). The first t vertices start at 1. -/
theorem jamison_runs (hn : 5≤n) (ht : 2≤k) (hl : k≤n)
    (hN : 4*n*max 1 (4*(n-k)-3)≤N) (hg : IsPrimitiveRoot g N) :
    (∃ S : Finset ℂ, S⊆roots N ∧ arc g k⊆S ∧ S.card=n ∧ (lines S).card=m) ↔
      Run.Possible n m k N :=
  Run.spectrum hn ht hl hN hg

theorem jamison_runs_low (hn : 5≤n) (ht : 2≤k) (hm : m+4≤2*n) (hN : m+2<N)
    (hg : IsPrimitiveRoot g N) :
    Run.Has g N n m k ↔
      ∃ h j, 0<h ∧ k≤j ∧ h∣N ∧
        ((m=(2*j-1)*h ∧ 2*n≤m+h) ∨
        (m+4=2*n ∧ m+2=(2*j-1)*h ∧ Even h ∧
          (h=2 ∨ ∃ d, 1<d ∧ Odd d ∧ d∣h))) :=
  Run.low_iff hn ht hm hN hg

theorem jamison_runs_high (ht : 2≤k) (hn : k≤n) (hl : 2*n≤m+3)
    (hN : 4*n*max 1 (4*(n-k)-3)≤N) (hg : IsPrimitiveRoot g N) :
    Run.Has g N n m k ↔ m+(k-2).choose 2≤n.choose 2 :=
  Run.high_iff ht hn hl hN hg

theorem jamison_runs_prime (hn : 5≤n) (ht : 2≤k) (hl : k≤n)
    (hN : 4*n*max 1 (4*(n-k)-3)≤N) (hg : IsPrimitiveRoot g N) (hp : Nat.Prime N) :
    Run.Has g N n m k ↔ 2*n≤m+3 ∧ m+(k-2).choose 2≤n.choose 2 :=
  Run.prime_iff hn ht hl hN hg hp

theorem jamison_integer_run (ht : 2≤k) (hn : k≤n) (hl : 2*n≤m+3)
    (hu : m+(k-2).choose 2≤n.choose 2) (hN : 4*n*max 1 (4*(n-k)-3)≤N) :
    ∃ A : Finset ℕ, A.card=n ∧ range k⊆A ∧ (∀ i∈A, 2*i<N) ∧
      (A.offDiag.image (fun u => u.1+u.2)).card=m := by
  obtain ⟨A,f⟩ := integer_model ht hn hl hu hN
  exact ⟨A,f.size,f.start,f.narrow,f.target⟩

theorem jamison_runs_order (hn : 5≤n) (hm : m+4≤2*n) (hN : m+2<N)
    (hg : IsPrimitiveRoot g N) :
    (∃ S : Finset ℂ, S.card=n ∧ (lines S).card=m ∧ ExactOrder S N) ↔
      Run.Has g N n m 2 :=
  (low_order hn hm hN).trans (Run.low_iff hn le_rfl hm hN hg).symm

theorem jamison_large_order (hn : 5≤n) (hm : 2*n≤m+3) (hu : m≤n.choose 2)
    (hN : 16*n^2≤N) :
    ∃ S : Finset ℂ, S.card=n ∧ (lines S).card=m ∧ ExactOrder S N :=
  all_large hn hm hu ((limit_upper (by omega) 2).trans hN)

theorem jamison_order_period (hn : 5≤n) (hN : 16*n^2≤N) :
    (∃ S : Finset ℂ, S.card=n ∧ (lines S).card=m ∧ ExactOrder S (N+Nat.lcm m (m+2))) ↔
      (∃ S : Finset ℂ, S.card=n ∧ (lines S).card=m ∧ ExactOrder S N) :=
  Run.periodic hn ((limit_upper (by omega) 2).trans hN)

end Directions
