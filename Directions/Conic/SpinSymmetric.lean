module

public import Directions.Conic.SpinDivisor

/-!
# A symmetric set needs an even polygon in every affine position
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid Phase
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}

theorem FitsOrder.size (he : FitsOrder P h) (hh : 0<h) : P.card≤h := by
  obtain ⟨F,hF⟩ := he
  have := card_le_card hF
  rwa [card_image_of_injective _ F.injective,card_roots hh] at this

theorem FitsOrder.count (he : FitsOrder P h) (hh : 0<h) : (lines P).card≤h := by
  obtain ⟨F,hF⟩ := he
  have hu : UnitSet (P.image F) := fun _ hx => roots_unit hh (hF hx)
  have hs : codes (P.image F) ⊆ (roots h).image (-·) := by
    intro x hx
    obtain ⟨u,hu',v,hv,hn,rfl⟩ := mem_codes.mp hx
    rw [code_chord (hu _ hu') (hu _ hv) hn]
    exact mem_image_of_mem _ (mul_mem_roots hh (hF hu') (hF hv))
  have hc := (card_le_card hs).trans card_image_le
  rwa [card_codes_affine,←card_lines,card_roots hh] at hc

theorem FitsOrder.even (he : FitsOrder P h) (hh : 0<h) (hp : 5≤P.card)
    (hc : ∀ x∈P, 2*z-x∈P) : Even h := by
  obtain ⟨F,hF⟩ := he
  let T : PlaneMap := AffineEquiv.pointReflection ℝ (F z)
  have ht (x : ℂ) : T x=2*F z-x := by
    rw [show T=AffineEquiv.pointReflection ℝ (F z) from rfl,AffineEquiv.pointReflection_apply]
    change F z-x+F z=_
    ring
  have hs (x) (hx : x∈P.image F) : T x∈P.image F := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨_,hc u hu,?_⟩
    have hl := affine_sub F (2*z-u) z
    rw [show 2*z-u-z=-(u-z) by ring,map_neg,←affine_sub] at hl
    rw [ht]
    linear_combination hl
  have hu : UnitSet (P.image F) := fun _ hx => roots_unit hh (hF hx)
  have ht₀ := fixed_centre T (by rw [card_image_of_injective P F.injective];omega) hu
    (fun x hx => hu _ (hs _ hx))
  rw [ht,sub_zero] at ht₀
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(P.image F).card by
    rw [card_image_of_injective P F.injective];omega)
  have hx' := (mem_roots hh).mp (hF (hs _ hx))
  apply Nat.not_odd_iff_even.mp
  intro ho
  rw [ht,ht₀,zero_sub,ho.neg_pow,(mem_roots hh).mp (hF hx)] at hx'
  norm_num at hx'

end Turn

end Directions
