module

public import Directions.Conic.GatePeaks

/-!
# Tight endpoint counts of the paired runs
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


def twins (n r : ℕ) := teeth ((n+1)/2) r+teeth (n/2) r

def across (n r : ℕ) := 2*width ((n+1)/2) (n/2) r

theorem peak_between (hn : 5≤n) :
    (across n r=n ↔ n%2=0 ∧ r=n/2-1) ∧
    (across n r+1=n ↔ n%2=1 ∧ (r=n/2-1 ∨ r=n/2)) ∧
    (across n r+2=n ↔ n%2=0 ∧ (r=n/2-2 ∨ r=n/2)) := by
  unfold across width
  omega

theorem peak_twins (hn : 5≤n) :
    (twins n r=n ↔ n%2=0 ∧ (n/2)%2=0 ∧ r=n/2-1) ∧
    (twins n r+1=n ↔ n%2=1 ∧ r=n/2-1+(n/2)%2) ∧
    (twins n r+2=n ↔ n%2=0 ∧ (n/2)%2=1 ∧ (r=n/2-2 ∨ r=n/2-1 ∨ r=n/2)) := by
  unfold twins teeth width
  split_ifs <;> omega

end Turn.Shapes

end Directions
