module

public import Lift30.Background.Groups.BasisAll

/-!
# An interval of quadratic length for every host polygon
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
variable {a : ℕ}

/-- The same integer pattern works at all orders and gives consecutive direction labels. -/
theorem jamison_universal_pattern (hn : 8≤n) (hl : 2*n≤m+3)
    (hu : m≤2*((n+2)^2/8)-5) :
    ∃ A : Finset ℕ, FullModel A n m (n/4+1) ∧
      ∀ {N : ℕ} {g : ℂ}, IsPrimitiveRoot g N → m≤N →
        A.image (g^·)⊆roots N ∧ arc g (n/4+1)⊆A.image (g^·) ∧
        (A.image (g^·)).card=n ∧ products (A.image (g^·))=shift g (arc g m) ∧
        (lines (A.image (g^·))).card=m ∧ ExactOrder (A.image (g^·)) N := by
  obtain ⟨A,f⟩ := quadratic hn hl hu
  exact ⟨A,f,fun hg h => f.universal (by omega) (by omega) hg h⟩

theorem jamison_quadratic_orders (hn : 8≤n) (hp : 0<N) (hl : 2*n≤m+3)
    (hu : m≤2*((n+2)^2/8)-5 ∨ m%2=1 ∧ m≤2*((n+3)^2/8)-9) :
    (∃ S : Finset ℂ, S.card=n ∧ (lines S).card=m ∧ ExactOrder S N) ↔ m≤N :=
  Full.orders hn hl hu hp

theorem jamison_quadratic_runs (hn : 8≤n) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hl : 2*n≤m+3) (hu : m≤2*((n+2)^2/8)-5 ∨ m%2=1 ∧ m≤2*((n+3)^2/8)-9)
    (hk : k≤n/4+1) : Run.Has g N n m k ↔ m≤N :=
  all_runs hn hl hu hp hg hk

theorem jamison_variable_block (ha : 3≤a) (hn : 2*a+1≤n) (hl : 2*n≤m+3)
    (hu : m+5≤2*((n+2-2*a)*a)) :
    ∃ A : Finset ℕ, range a⊆A ∧ A⊆range m ∧ A.card=n ∧ Run.sums A=Icc 1 m := by
  obtain ⟨A,f⟩ := Full.model ha hn hl hu
  exact ⟨A,f.start,f.span,f.size,f.sums_eq⟩

end Directions
