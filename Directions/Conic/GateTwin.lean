module

public import Directions.Conic.GateSingle

/-!
# At most six labels before enforcing adjacency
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


theorem full_double (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1)) :
    Full (doubleArc g n) s ↔ n%2=0 ∧
      (s=-g^(n/2-1) ∨ ((n/2)%2=0 ∧ s=g^(n/2-1))) := by
  change Loss (doubleArc g n) 0 s ↔ _
  rw [paired_loss hn hg hd (by omega)]
  simp only [Nat.add_zero,(peak_between hn).1,(peak_twins hn).1,←and_assoc,exists_eq_right]
  tauto

theorem peak_double (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1)) :
    Peak (doubleArc g n) s ↔ n%2=1 ∧
      (s=-g^(n/2-1) ∨ s=-g^(n/2) ∨ s=g^(n/2-1+(n/2)%2)) := by
  change Loss (doubleArc g n) 1 s ↔ _
  rw [paired_loss hn hg hd (by omega)]
  simp only [(peak_between hn).2.1,(peak_twins hn).2.1,and_or_left,exists_or,
    ←and_assoc,exists_eq_right]
  tauto

theorem next_double (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct (g^2) (n-1)) :
    Next (doubleArc g n) s ↔ n%2=0 ∧
      (s=-g^(n/2-2) ∨ s=-g^(n/2) ∨
        ((n/2)%2=1 ∧ (s=g^(n/2-2) ∨ s=g^(n/2-1) ∨ s=g^(n/2)))) := by
  change Loss (doubleArc g n) 2 s ↔ _
  rw [paired_loss hn hg hd (by omega)]
  simp only [(peak_between hn).2.2,(peak_twins hn).2.2,and_or_left,exists_or,
    ←and_assoc,exists_eq_right]
  tauto

end Turn.Shapes

end Directions
