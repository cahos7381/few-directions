module

public import Lift30.Background.Supports.StretchPlane

/-!
# Quantitative improvement of the order bound in the concentrated regime
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open scoped Classical Pointwise
open Wiring Turn Turn.Shapes Turn.Petals Phase
variable {P S : Finset ℂ} {n m i j k h r N : ℕ} {g : ℂ} {F : PlaneMap}

open Pressure

theorem jamison_order_bonus (hp : 0<N) (hn : 0<P.card) (hf : FitsOrder P N) :
    P.card^2+2+bonus P.card (Pressure.loss P) (parityCost N) ≤
      N+parityCost N+3*P.card+2*Pressure.loss P*(Pressure.loss P+parityCost N+1) :=
  plane_bonus hp hf hn

theorem jamison_order_narrow (hp : 0<N) (hn : 0<P.card) (hf : FitsOrder P N)
    (hs : P.card≤2*Pressure.loss P+4+parityCost N) :
    P.card^2+2≤N+parityCost N+3*P.card+2*Pressure.loss P*(Pressure.loss P+parityCost N) := by
  have h := plane_bonus hp hf hn
  rw [bonus_full hs,mul_add (2*Pressure.loss P) (Pressure.loss P+parityCost N),mul_one] at h
  omega

theorem jamison_order_concentration (hp : 0<N) (hn : 0<P.card) (hf : FitsOrder P N)
    (hs : N+parityCost N+3*P.card+2*Pressure.loss P*(Pressure.loss P+parityCost N)<P.card^2+2) :
    ∃ L : PlaneMap, ∃ A : Finset ℂˣ, ∃ c : ℂˣ, P.image L=coords A ∧
      coords A⊆roots N ∧ A.card=P.card ∧
      (restricted A).card=(lines P).card ∧ Focus A (parityCost N) c ∧
      (single A c).card+(2*Pressure.loss P+2+parityCost N)=P.card ∧
      P.card^2+4 ≤ N+parityCost N+3*P.card+2*Pressure.loss P*(Pressure.loss P+parityCost N)+
        2*(restricted (single A c)).card :=
  plane_focus hp hf hn hs

theorem jamison_ten_fortythree (hp : 0<N) (he : Even N) (hf : FitsOrder P N)
    (hn : P.card=10) (hm : (lines P).card=43) : 54≤N := by
  have hk : parityCost N=2 := ite_eq_right (Nat.not_odd_iff_even.mpr he)
  have hd : Pressure.loss P=2 := by rw [Pressure.loss,hn,hm];decide
  have h := jamison_order_narrow hp (by rw [hn];decide) hf (by rw [hn,hd,hk])
  rw [hn,hk,hd] at h
  omega

end Directions
