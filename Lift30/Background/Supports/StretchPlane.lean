module

public import Lift30.Background.Supports.StretchOrder

/-!
# Recovering the full reflected layer and the improved order bound in the plane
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
theorem plane_bonus (hp : 0<N) (hf : FitsOrder P N) (hn : 0<P.card) :
    P.card^2+2+bonus P.card (loss P) (parityCost N) ≤
      N+parityCost N+3*P.card+2*loss P*(loss P+parityCost N+1) := by
  obtain ⟨A,ha,hc,hm⟩ := presentation hp hf
  have hh := improve (card_pos.mp (by omega : 0<A.card)) (cost_le hp ha) (order_limit hp ha)
  rwa [lost,hc,hm] at hh

theorem plane_focus (hp : 0<N) (hf : FitsOrder P N) (hn : 0<P.card)
    (hs : N+parityCost N+3*P.card+2*loss P*(loss P+parityCost N)<P.card^2+2) :
    ∃ F : PlaneMap, ∃ A : Finset ℂˣ, ∃ c : ℂˣ, P.image F=coords A ∧
      coords A⊆roots N ∧ A.card=P.card ∧
      (restricted A).card=(lines P).card ∧ Focus A (parityCost N) c ∧
      (single A c).card+(2*loss P+2+parityCost N)=P.card ∧
      P.card^2+4 ≤ N+parityCost N+3*P.card+2*loss P*(loss P+parityCost N)+
        2*(restricted (single A c)).card := by
  obtain ⟨F,hF⟩ := hf
  have hu : ∀ x∈P.image F, ‖x‖=1 := fun _ hx => roots_unit hp (hF hx)
  obtain ⟨A,hA⟩ := exists_lift hu
  have ha : coords A⊆roots N := hA.symm ▸ hF
  have hc : A.card=P.card := by rw [←card_coords,hA,card_image_of_injective _ F.injective]
  have hm : (restricted A).card=(lines P).card := by
    rw [←card_codes_units (by rwa [hA]),hA,card_codes_affine,card_lines]
  have he : lost A=loss P := by rw [lost,hc,hm,loss]
  have h : Near A (parityCost N) N := by
    rw [Near,hc,he,mul_add (2*loss P) (loss P+parityCost N),mul_one]
    omega
  obtain ⟨c,f⟩ := h.focus (card_pos.mp (by omega)) (cost_le hp ha) (order_limit hp ha)
  refine ⟨F,A,c,hA.symm,ha,hc,hm,f,by rw [←he,←hc];exact f.sizes.2,?_⟩
  have ht := f.estimate (order_limit hp ha)
  rw [hc,he,mul_add (2*loss P) (loss P+parityCost N),mul_one] at ht
  omega

end Pressure

end Directions
