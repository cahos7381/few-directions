/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketAssembly

/-!
# A short-window layout at all but a negligible fraction of the observed crossings
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

open Bands

variable {P : Flow Ω} {ω : Ω} {N R M T L J l B C H K : ℕ} {Q D : ℤ → ℂ} {G : Set ℂ}

theorem support_bill (hd : P.Travelling ω) (C c L q l : ℕ) (hc : 0<c) :
    ∀ᶠ R : ℕ in atTop, ∀ᶠ T : ℕ in atTop, ∀ M : ℕ, ∀ {Q D : ℤ → ℂ} {G : Set ℂ} {J : ℕ},
      P.RayPlot ω J (c*T) Q D G → P.Faithful ω Q (c*T) →
      q*((P.untwinned ω Q L (c*T) T R M l (T/(C+1))).card +
        2*(P.missed ω Q (c*T) R (T/(C+1))).card*(Tail.axis (c*T)).card) < T^2 := by
  let d := 2*(C+1)
  let a := 2*c+1
  let b := 7*c
  filter_upwards [eventually_gt_atTop (q*(d*a^2*b + 4*d^2*a^3*b))] with R hR
  have hr := (Nat.zero_le _).trans_lt hR
  filter_upwards [eventually_ge_atTop R,eventually_ge_atTop (C+1)] with T hT ht M Q D G J hp hf
  have hn := hr.trans_le hT
  have hz : R*(Tail.axis (c*T/R+1)).card ≤ b*T :=
    (axis_bins (hT.trans (Nat.le_mul_of_pos_left _ hc))).trans_eq (mul_assoc ..).symm
  have hu := bills hn (fair_cut C ht).2 (axis_lin c hn) hz (hp.twins_bound hd hf hr L T M l _)
    (hp.misses_bound hr _)
  apply Nat.lt_of_mul_lt_mul_left (a:=R)
  rw [mul_left_comm R]
  exact (Nat.mul_le_mul_left _ hu).trans_lt
    (by rw [←mul_assoc];exact Nat.mul_lt_mul_of_pos_right hR (pow_pos hn _))

theorem FiniteSpeeds.patches (hp : P.FiniteSpeeds ω) (hd : P.Travelling ω)
    (hs : P.Single ω) (he : P.Separated ω) (L C q l : ℕ) :
    ∃ H : ℕ, ∀ᶠ T : ℕ in atTop, ∀ {Q D : ℤ → ℂ} {G : Set ℂ} {J : ℕ},
      P.RayPlot ω J ((C+1)*T) Q D G → P.Faithful ω Q ((C+1)*T) →
      q*(P.uncovered ω Q L ((C+1)*T) T H l).card < T^2 := by
  obtain ⟨H,c,_,h⟩ := hp.coupled he L C (3*q)
  obtain ⟨R,hr,hb⟩ := ((hp.rough_small hd hs he L (C+1) l (3*q) (Nat.succ_pos _)).and
    (support_bill hd c (C+1) L (3*q) l (Nat.succ_pos _))).exists
  obtain ⟨M,hM⟩ := hr
  refine ⟨M,?_⟩
  filter_upwards [h 0,hM,hb,eventually_ge_atTop (c+1)] with T hu hv hw ht Q D G J hQ hf
  have h₀ := (fair_cut c ht).1
  have h₁ := hu hQ h₀
  have h₂ := hv hQ
  have h₃ := hw M hQ hf
  have h₄ := uncovered_bound hd h₀ Q L ((C+1)*T) H 0 R M l
  linarith only [h₁,h₂,h₃,Nat.mul_le_mul_left q h₄]

end Flow

end Directions.BandGap.Lift.Rank.Wild
