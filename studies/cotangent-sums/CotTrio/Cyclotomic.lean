/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.Tables

/-!
# Cyclotomic identities for the three tables
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace Trio
open EvenStep

theorem half (hm : 0<m) (hw : IsPrimitiveRoot w (2*m)) : w^m= -1 := by
  have hi : w ∈ roots (2*m) := (mem_roots (by omega : 0<2*m)).mpr hw.pow_eq_one
  exact (half_sign hm hi).resolve_left (hw.pow_ne_one_of_pos_of_lt hm.ne' (by omega))

theorem exclude (hw : IsPrimitiveRoot w h) (hj : 0<j) (hk : j*2<h) :
    w^j+1≠0 := by
  intro he
  apply hw.pow_ne_one_of_pos_of_lt (by omega : j*2≠0) hk
  rw [pow_mul,show w^j= -1 by linear_combination he]
  norm_num

theorem phi18 (hw : IsPrimitiveRoot w 18) : w^6-w^3+1=0 := by
  apply mul_left_cancel₀ (exclude hw (j:=3) (by decide) (by decide))
  linear_combination half (m:=9) (by decide) hw

theorem phi30 (hw : IsPrimitiveRoot w 30) :
    w^8+w^7-w^5-w^4-w^3+w+1=0 := by
  apply mul_left_cancel₀ (exclude hw (j:=3) (by decide) (by decide))
  apply mul_left_cancel₀ (exclude hw (j:=5) (by decide) (by decide))
  linear_combination (w+1)*half (m:=15) (by decide) hw

theorem same_sum (hw : IsPrimitiveRoot w h) {a b : ℕ × ℕ} (ha : valid h a)
    (hb : valid h b) (he :
      (1-w^(a.1+a.2))*(1-w^b.1)*(1-w^b.2)=(1-w^(b.1+b.2))*(1-w^a.1)*(1-w^a.2)) :
    sum w a=sum w b := by
  have h₁ := sub_ne_zero.mpr (hw.pow_ne_one_of_pos_of_lt ha.1.ne' ha.2.1).symm
  have h₂ := sub_ne_zero.mpr (hw.pow_ne_one_of_pos_of_lt ha.2.2.1.ne' ha.2.2.2).symm
  have h₃ := sub_ne_zero.mpr (hw.pow_ne_one_of_pos_of_lt hb.1.ne' hb.2.1).symm
  have h₄ := sub_ne_zero.mpr (hw.pow_ne_one_of_pos_of_lt hb.2.2.1.ne' hb.2.2.2).symm
  unfold sum value
  rw [pow_add,pow_add] at he
  field_simp
  linear_combination 2*he

theorem equal_A (hw : IsPrimitiveRoot w 18) : A.equal w := by
  have h := phi18 hw
  obtain ⟨ha,hb,hc⟩ := A.good
  constructor
  · apply same_sum hw hb ha
    change (1-w^10)*(1-w^1)*(1-w^16)=(1-w^17)*(1-w^2)*(1-w^8)
    linear_combination (-w+w^2-w^4+w^5+w^8-w^10+w^11-w^13-w^16+w^17-w^19+w^20)*h
  · apply same_sum hw hc ha
    change (1-w^7)*(1-w^1)*(1-w^16)=(1-w^17)*(1-w^3)*(1-w^4)
    linear_combination (-w+w^3+w^6-w^7+w^8-w^10+w^11-w^12-w^15+w^17)*h

theorem equal_B (hw : IsPrimitiveRoot w 30) : B.equal w := by
  have h := phi30 hw
  obtain ⟨ha,hb,hc⟩ := B.good
  constructor
  · apply same_sum hw hb ha
    change (1-w^16)*(1-w^1)*(1-w^28)=(1-w^29)*(1-w^2)*(1-w^14)
    linear_combination (-w+2*w^2-2*w^3+w^4-w^6+2*w^7-2*w^8+w^9+w^14-w^15+w^17-w^18+w^19-w^20+w^22-w^23-w^28+2*w^29-2*w^30+w^31-w^33+2*w^34-2*w^35+w^36)*h
  · apply same_sum hw hc ha
    change (1-w^8)*(1-w^1)*(1-w^28)=(1-w^29)*(1-w^3)*(1-w^5)
    linear_combination (-w+w^2-w^4+2*w^5-2*w^6+2*w^7-2*w^8+2*w^9-w^10+w^12-2*w^13+3*w^14-3*w^15+2*w^16-w^17+w^19-2*w^20+2*w^21-2*w^22+2*w^23-2*w^24+w^25-w^27+w^28)*h

theorem equal_C (hw : IsPrimitiveRoot w 30) : C.equal w := by
  have h := phi30 hw
  obtain ⟨ha,hb,hc⟩ := C.good
  constructor
  · apply same_sum hw hb ha
    change (1-w^23)*(1-w^4)*(1-w^5)=(1-w^9)*(1-w^2)*(1-w^21)
    linear_combination (w^2-w^3-w^8+2*w^9-2*w^10+w^11-w^13+2*w^14-2*w^15+w^16+w^21-w^22)*h
  · apply same_sum hw hc ha
    change (1-w^11)*(1-w^4)*(1-w^5)=(1-w^9)*(1-w^3)*(1-w^8)
    linear_combination (w^3-2*w^4+w^5-w^7+2*w^8-w^9)*h

end Trio

end Cotangent

