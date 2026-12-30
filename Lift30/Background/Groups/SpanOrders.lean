module

public import Lift30.Background.Groups.SpanUniform

/-!
# Coincident realization at every admissible order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Join

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Full
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {s z M L₀ : ℕ}

theorem realize (hn : 66≤n) (hl : 2*n≤m+3) (hu : Fits n m) :
    ∃ A, FullModel A n m ((n+1)/23) := by
  obtain ⟨a,A,-,hk,hA⟩ := fitted hn hl hu
  exact ⟨A,(range_mono (by omega : (n+1)/23≤a)).trans hA.start,hA.span,hA.size,hA.sums_eq⟩

theorem all_orders (hn : 66≤n) (hl : 2*n≤m+3) (hu : Fits n m) (hp : 0<N) :
    Run.Order n m N ↔ m≤N := by
  obtain ⟨_,h⟩ := Join.realize hn hl hu
  exact h.orders (by omega) (by omega) hp

theorem all_runs (hn : 66≤n) (hl : 2*n≤m+3) (hu : Fits n m)
    (hp : 0<N) (hg : IsPrimitiveRoot g N) (hk : k≤(n+1)/23) :
    Run.Has g N n m k ↔ m≤N := by
  obtain ⟨_,h⟩ := Join.realize hn hl hu
  exact ⟨fun h' => (Flank.host_bound hp h').2,fun hN => h.has hp hg hN hk⟩

end Turn.Join

end Directions
