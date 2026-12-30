import Rotation29
import Envelope29

/-!
# The two polynomial witnesses and the supremum of the finite family

The parameter n counts terms, so n = 5 and n = 29 give degrees six and
thirty. The supremum concerns ratios subject to the stated inequalities.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
noncomputable section

namespace Directions.RotationEnvelope29

open Finset Set

theorem new_polynomial (x : ℝ) : part 29 x = Volterra.poly29 x := by
  norm_num [part, coeff, sum_range_succ, Volterra.poly29]
  ring

def rates : Set ℝ :=
  { r | ∃ (n : ℕ) (b t H : ℝ),
      b ∈ Icc (0:ℝ) 1 ∧ 2*t^2 ≤ (1-b)^2 ∧ 0 < t+H ∧
      (∀ x ∈ Icc (0:ℝ) 1, b*x - part n x ≤ H) ∧
      r = (b-1/2+2*t)/(t+H) }

theorem mem_old : (69880/45961:ℝ) ∈ rates := by
  refine ⟨5,13/25,1697/5000,12021/100000,by constructor <;> norm_num,
    by norm_num,by norm_num,?_,by norm_num⟩
  intro x hx
  rw [old_polynomial]
  exact Volterra.poly_cap hx.1

theorem mem_new : (17464090661565/11484818243323:ℝ) ∈ rates := by
  refine ⟨29,833/1600,3389693132313/10000000000000,6021170825081/50000000000000,
    by constructor <;> norm_num,by norm_num,by norm_num,?_,by norm_num⟩
  intro x hx
  rw [new_polynomial]
  exact Volterra.poly_cap29 hx.1

theorem range_width :
    0 ≤ sSup rates - 17464090661565/11484818243323 ∧
    sSup rates - 17464090661565/11484818243323 < 28/10^15 := by
  have h : ∀ r ∈ rates, r ≤ R := by
    rintro _ ⟨n,b,t,H,hb,ht,hd,hc,rfl⟩
    exact (all_degrees n hb ht hd hc).le
  have h₁ := le_csSup (show BddAbove rates from ⟨R,h⟩) mem_new
  have h₂ := csSup_le (show rates.Nonempty from ⟨_,mem_old⟩) h
  exact ⟨sub_nonneg.mpr h₁,(sub_le_sub_right h₂ _).trans_lt gap.2⟩

theorem strict_gain :
    (69880/45961:ℝ) < 1.5206 ∧ (1.5206:ℝ) < 17464090661565/11484818243323 := by
  norm_num

end Directions.RotationEnvelope29

#print axioms Directions.RotationEnvelope29.mem_old
#print axioms Directions.RotationEnvelope29.mem_new
#print axioms Directions.RotationEnvelope29.range_width
#print axioms Directions.RotationEnvelope29.strict_gain
