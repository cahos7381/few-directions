module

public import Directions.Conic.GateSide

/-!
# At most four possible neighbours for a full single run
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


theorem full_single (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct g (2*n-2)) :
    Full (arc g n) s ↔ n%2=0 ∧ s=g^(n-1) := by
  change Loss (arc g n) 0 s ↔ _
  rw [single_loss hn hg hd (by omega)]
  simp only [Nat.add_zero,teeth_full hn]
  exact ⟨by rintro ⟨r,h,h₁,rfl⟩;exact ⟨h₁,h⟩,fun ⟨h,e⟩ => ⟨_,e,h,rfl⟩⟩

theorem next_single (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct g (2*n-2)) :
    Next (arc g n) s ↔ n%2=0 ∧
      (s=g^(n-3) ∨ s=g^(n-2) ∨ s=g^n ∨ s=g^(n+1)) := by
  change Loss (arc g n) 2 s ↔ _
  rw [single_loss hn hg hd (by omega)]
  simp only [teeth_next hn,and_or_left,exists_or,←and_assoc,exists_eq_right]
  tauto

theorem peak_single (hn : 5≤n) (hg : ‖g‖=1) (hd : Distinct g (2*n-2)) :
    Peak (arc g n) s ↔ n%2=1 ∧
      (s=g^(n-2) ∨ s=g^(n-1) ∨ s=g^n) := by
  change Loss (arc g n) 1 s ↔ _
  rw [single_loss hn hg hd (by omega)]
  simp only [teeth_peak hn,and_or_left,exists_or,←and_assoc,exists_eq_right]
  tauto

end Turn.Shapes

end Directions
