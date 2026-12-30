module

public import Lift30.Background.Groups.WeightChords

/-!
# A forced large parallel family in a small polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Turn Turn.Shapes Turn.Rim Turn.Neck
variable {A : Finset ℂˣ} {P S : Finset ℂ} {F : PlaneMap} {k a b n m N u v w h t : ℕ}

theorem capped (hp : 0<N) (hf : FitsOrder P N) (hn : 0<P.card)
    (ht : 1≤t) (hh : ∀ v∈codes P, (lineEnds P v).card≤2*t) :
    P.card^2+2≤N+parityCost N+3*P.card+2*loss P*(t+parityCost N) := by
  obtain ⟨F,hF⟩ := hf
  obtain ⟨A,hA⟩ := exists_lift (P:=P.image F) (fun _ hx => roots_unit hp (hF hx))
  have hs : coords A⊆roots N := hA.symm ▸ hF
  have hu : ∀ x∈coords A, ‖x‖=1 := fun _ hx => roots_unit hp (hs hx)
  have hc : A.card=P.card := by rw [←card_coords,hA,card_image_of_injective _ F.injective]
  have hw (z : ℂˣ) : excess A z≤2*t-2 := by
    unfold excess
    apply Nat.sub_le_sub_right
    by_cases hz : z∈restricted A
    · have hk := code_units hu hz
      rw [hA] at hk
      obtain ⟨v,hv,he⟩ := lineEnds_affine F hk
      rw [←card_coords,endpoints_eq hu,hA,he,card_image_of_injective _ F.injective]
      exact hh v hv
    rw [empty hz,card_empty]
    omega
  have hd : lost A=loss P := by
    rw [lost,loss,hc,←card_codes_units hu,hA,card_codes_affine,card_lines]
  have h := by_multiplicity (card_pos.mp (by omega : 0<A.card)) (cost_le hp hs) hw
  rw [hc,hd,show 2*t-2+2*parityCost N+2=2*(t+parityCost N) by omega,
    ←mul_assoc,mul_comm (loss P) 2] at h
  have := order_limit hp hs
  have := marked_le A
  omega

theorem popular (hp : 0<N) (hf : FitsOrder P N) (hn : 0<P.card) (ht : 1≤t)
    (hs : N+parityCost N+3*P.card+2*loss P*(t+parityCost N)<P.card^2+2) :
    ∃ v∈codes P, 2*t<(lineEnds P v).card := by
  by_contra! h
  exact hs.not_ge (capped hp hf hn ht h)

end Pressure

end Directions
