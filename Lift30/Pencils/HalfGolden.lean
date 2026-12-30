/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfRealize

/-!
# An algebraic non-torsion rotation with four common chords and one extra hit
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Resonance
open _root_.Directions.Chord

open scoped ComplexConjugate

def pole (v : ℂ) := v^4-v^6
def shift (v : ℂ) := partner (pole v) v

variable {v w : ℂ} {k : ℕ}

theorem value (_hw : IsPrimitiveRoot w 60) : pole (w^3)=(w^2)^6-(w^2)^9 := by
  unfold pole;ring

theorem valid (hw : IsPrimitiveRoot w 60) (hk : 0<k) : Wheel.Valid (60*k) (pole (w^3)) := by
  rw [value hw,show 60*k=30*(2*k) by omega]
  exact Wheel.Seven.valid (hw.pow (by decide) (by decide)) (by omega)

theorem cardinal (hw : IsPrimitiveRoot w 60) (hk : 0<k) :
    (Wheel.ends (60*k) (pole (w^3))).card=14 := by
  rw [value hw,show 60*k=30*(2*k) by omega]
  exact Wheel.Seven.exact_ends Wheel.ceiling (hw.pow (by decide) (by decide)) (by omega)

theorem half (hv : IsPrimitiveRoot v 20) : v^10= -1 := by
  apply (sq_eq_one_iff.mp (show (v^10)^2=1 by rw [←pow_mul];exact hv.pow_eq_one)).resolve_left
  exact hv.pow_ne_one_of_pos_of_lt (by decide) (by decide)

theorem phi (hv : IsPrimitiveRoot v 20) :
    v^8-v^6+v^4-v^2+1=0 := by
  have hc : v^2+1≠0 := by
    intro h
    apply hv.pow_ne_one_of_pos_of_lt (l:=4) (by decide) (by decide)
    linear_combination (v^2-1)*h
  apply mul_left_cancel₀ hc
  linear_combination half hv

theorem ratio (hv : IsPrimitiveRoot v 20) (ho : ‖pole v‖≠1) (hr : conj (pole v)=pole v) :
    1-v*pole v≠0 ∧ shift v*(1-v*pole v)=pole v-v := by
  have hu := hv.norm'_eq_one (by decide)
  constructor
  · intro h
    have hs := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one,norm_mul,hu,one_mul] at hs
    exact ho hs.symm
  have ht : Through (pole v) v (shift v) := through_partner hu ho
  rw [Through,hr] at ht
  linear_combination -ht

theorem chord9 (hv : IsPrimitiveRoot v 20) (ho : ‖pole v‖≠1) (hr : conj (pole v)=pole v) :
    Through (pole v) (v^9) (shift v * v^6) := by
  obtain ⟨hn,he⟩ := ratio hv ho hr
  rw [Through,hr]
  apply mul_left_cancel₀ hn
  unfold pole at he ⊢
  linear_combination
    (v^15*(v^4-v^6)-v^6)*he +
    (v^17-2*v^15+v^13+v^12-v^10-v^7-v^6+2*v^5+v^4-2*v^3+2*v) * half hv -
    2*v * phi hv

theorem chord13 (hv : IsPrimitiveRoot v 20) (ho : ‖pole v‖≠1) (hr : conj (pole v)=pole v) :
    Through (pole v) (v^13) (shift v * v^7) := by
  obtain ⟨hn,he⟩ := ratio hv ho hr
  rw [Through,hr]
  apply mul_left_cancel₀ hn
  unfold pole at he ⊢
  linear_combination
    (v^20*(v^4-v^6)-v^7)*he +
    (v^22-2*v^20+v^18+v^17-v^15-v^12+v^10-v^7+v^5-v^3+v^2+v-1) * half hv +
    (-v+1) * phi hv

theorem chord17 (hv : IsPrimitiveRoot v 20) (ho : ‖pole v‖≠1) (hr : conj (pole v)=pole v) :
    Through (pole v) (v^17) (shift v * v^9) := by
  obtain ⟨hn,he⟩ := ratio hv ho hr
  rw [Through,hr]
  apply mul_left_cancel₀ hn
  unfold pole at he ⊢
  linear_combination
    (v^26*(v^4-v^6)-v^9)*he +
    (v^28-2*v^26+v^24+v^23-v^21-v^18+2*v^16-2*v^14-v^13+v^12+v^11+v^8-v^7-2*v^6+v^5+2*v^4-v^3-v^2+v+1) * half hv +
    (-v-1) * phi hv

theorem chord5 (hv : IsPrimitiveRoot v 20) (ho : ‖pole v‖≠1) (hr : conj (pole v)=pole v) :
    Through (pole v) (v^5) (shift v ^2 * v^11) := by
  obtain ⟨hn,he⟩ := ratio hv ho hr
  rw [Through,hr]
  apply mul_left_cancel₀ (pow_ne_zero 2 hn)
  have hs := congrArg (fun a : ℂ => a^2) he
  unfold pole at hs ⊢
  linear_combination
    (v^16*(v^4-v^6)-v^11)*hs +
    (-v^24+3*v^22-3*v^20-2*v^19+v^18+4*v^17-2*v^15-v^13-2*v^12+2*v^11+2*v^10-2*v^7-v^6+v^5+v^4-2*v^3+2*v) * half hv -
    2*v * phi hv

end Resonance
end HalfFan

end Directions.BandGap.Lift

