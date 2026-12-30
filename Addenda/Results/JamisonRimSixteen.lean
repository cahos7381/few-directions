module

public import Addenda.Configurations.Rim28Main

/-!
# Simultaneous signs for products of two odd layers a quarter-turn apart
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Rim28 Biquad Biquad.Dyadic Biquad.Dyadic.Quad Directions.Torsion
open scoped Classical
variable {h : ℕ} {S T : Finset (ℂ × ℂ)} {Q : Quad} {z : ℂ}

theorem jamison_rim_same_sixteen (ho : Odd h) (hx : ∀ p ∈ S, p.1^h = 1)
    (hy : ∀ p ∈ S, Sign (p.2^h)) (he : ∀ p ∈ S, Q.Holds p.1 p.2) :
    S.card ≤ 16 ∧ (12 < S.card → Q.Integral ∧ Q.e/2 ∉ O) :=
  same_layers ho hx hy he

theorem jamison_rim_joint_sixteen (ho : Odd h) (hz : z^2 = -1)
    (hs : ∀ p ∈ S, p.1^h = 1 ∧ Sign (p.2^h))
    (ht : ∀ p ∈ T, (p.1^h)^2 = -1 ∧ p.2^h = z)
    (he : ∀ p ∈ S, Q.Holds p.1 p.2) (hf : ∀ p ∈ T, Q.Holds p.1 p.2) :
    S.card+T.card ≤ 16 :=
  Rim28.signs ho hz hs ht he hf

end Directions
