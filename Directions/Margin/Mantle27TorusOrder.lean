module

public import Directions.Margin.Mantle27TorusUniform

/-!
# A scaled double root at twice an odd order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Biquad

open Directions.Torsion
variable {S : Finset (ℂ × ℂ)} {h m : ℕ} {d e f D u : ℂ}

theorem torsion_scaled_twice (hm : Odd m) (hu : u ≠ 0)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots (2*m)) (hy : ∀ p ∈ S, p.2 ∈ Directions.roots (2*m))
    (hPQ : ∀ p ∈ S, ((-u)*p.1^2+2*p.1+(-u⁻¹))*(d*p.2^2+e*p.2+f) = D*p.1*p.2) :
    S.card ≤ 32 := by
  let g (p : ℂ × ℂ) := (u*p.1,p.2)
  have h₀ := hu
  have hi : Function.Injective g := by
    intro p q h
    obtain ⟨hf',hs⟩ := Prod.mk.inj h
    exact Prod.ext (mul_left_cancel₀ h₀ hf') hs
  have ha : Scaled (S.image g) Prod.fst Prod.snd (2*m) u⁻¹ 1 := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    simpa only [g,inv_mul_cancel_left₀ h₀,one_mul] using And.intro (hx q hq) (hy q hq)
  rw [← card_image_of_injective S hi]
  apply torsion_twice_all (e:=e) hm (inv_ne_zero h₀) one_ne_zero hd hf hD ha
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  simp only [g]
  linear_combination u*hPQ q hq+(d*q.2^2+e*q.2+f)*(mul_inv_cancel₀ h₀)

end Biquad

end Directions
