module

public import Directions.Conic.FormColors

/-!
# Even and reversed odd positions are runs of the same rotation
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
    {n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


namespace Alternating
variable (h : Alternating W n s t)
include h

theorem even (hi : 2*i+1<n) : W (2*i)*W (2*i+1)=s := by
  induction i with
  | zero => exact h.init
  | succ i ih =>
    have hi' := ih (by omega)
    have hm : W (2*i+1)*W (2*i+2)=t := by
      rcases h.next (2*i) (by omega) with hl|hl
      · exact hl.2
      exact hl.2.trans (hi'.symm.trans hl.1)
    rw [show 2*(i+1)=2*i+2 by omega]
    rcases h.next (2*i+1) (by omega) with hl|hl
    · exact hl.2.trans (hm.symm.trans hl.1)
    exact hl.2

theorem odd (hi : 2*i+2<n) : W (2*i+1)*W (2*i+2)=t := by
  rcases h.next (2*i) hi with hl|hl
  · exact hl.2
  exact hl.2.trans ((h.even (by omega)).symm.trans hl.1)

theorem forward (hi : 2*i<n) : W (2*i)=(t/s)^i := by
  induction i with
  | zero => simpa using h.one
  | succ i ih =>
    have hi' := ih (by omega)
    rw [pow_succ,←hi',←h.even (i:=i) (by omega),←h.odd (i:=i) (by omega),
      show 2*(i+1)=2*i+2 by omega]
    have hv := h.nz (2*i) (by omega)
    have hw := h.nz (2*i+1) (by omega)
    field_simp

theorem backward (hi : 2*i+1<n) : W (2*i+1)*(t/s)^i=s := by
  rw [←h.forward (by omega),mul_comm,h.even hi]

theorem reversed (hs : s≠0) (ht : t≠0) (hn : 2*q≤n) (hi : i<q) :
    W (2*(q-1-i)+1)=W (2*(q-1)+1)*(t/s)^i := by
  apply mul_right_cancel₀ (pow_ne_zero (q-1-i) (div_ne_zero ht hs))
  rw [mul_assoc,←pow_add,show i+(q-1-i)=q-1 by omega,h.backward (by omega),h.backward (by omega)]
end Alternating

end Turn.Shapes

end Directions
