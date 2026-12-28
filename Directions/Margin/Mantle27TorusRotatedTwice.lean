module

public import Directions.Margin.Mantle27TorusRotatedSlice

/-!
# Thirty-two points at twice-odd order for every pair of scales
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.Biquad
open Directions.Torsion

variable {S : Finset (ℂ × ℂ)} {m : ℕ} {u v d e f D : ℂ}

open IntermediateField

theorem torsion_rotated_twice (hm : Odd m)
    (hu : u ≠ 0) (hz : u ∈ ℚ⟮Directions.Apex.edge (2*m)⟯)
    (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hx : ∀ p ∈ S, p.1 ∈ Directions.roots (2*m))
    (hy : ∀ p ∈ S, p.2 ∈ Directions.roots (2*m))
    (he : ∀ p ∈ S, ((-u)*p.1^2+2*p.1+(-u⁻¹))*(d*p.2^2+e*p.2+f)=D*p.1*p.2) :
    S.card ≤ 32 := by
  let T := S.filter (fun p => p.2^m = 1)
  let U := S.filter (fun p => ¬p.2^m = 1)
  have ht : T.card ≤ 16 :=
    Dyadic.rotated_slice hm (.inl rfl) hu hd hf hD hz
      (fun p hp => Polar.half_sign hm.pos (hx p (mem_filter.mp hp).1))
      (fun p hp => (mem_filter.mp hp).2)
      (fun p hp => he p (mem_filter.mp hp).1)
  have hu : U.card ≤ 16 :=
    Dyadic.rotated_slice hm (.inr rfl) hu hd hf hD hz
      (fun p hp => Polar.half_sign hm.pos (hx p (mem_filter.mp hp).1))
      (fun p hp => (Polar.half_sign hm.pos (hy p (mem_filter.mp hp).1)).resolve_left
        (mem_filter.mp hp).2)
      (fun p hp => he p (mem_filter.mp hp).1)
  have hcard : T.card + U.card = S.card :=
    card_filter_add_card_filter_not (s:=S) (fun p => p.2^m = 1)
  omega

theorem torsion_twice_all (hm : Odd m)
    (hu : u ≠ 0) (hv : v ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hD : D ≠ 0)
    (hs : Scaled S Prod.fst Prod.snd (2*m) u v)
    (he : ∀ p ∈ S, ((-1)*p.1^2+2*p.1+(-1))*(d*p.2^2+e*p.2+f)=D*p.1*p.2) :
    S.card ≤ 32 := by
  by_cases hc : 8 < S.card
  swap
  · omega
  have h₀ : (-1:ℂ) ≠ 0 := by norm_num
  obtain ⟨A,hr,hp,_,_,_,heq⟩ := rectangle_data h₀ h₀ hd hf hD (b:=2) (e:=e) (.inl (by norm_num))
  have hz := Dyadic.many_phase hr hp (Nat.mul_pos (by decide) hm.pos) hu hv hs
    (fun p h => (heq _ _).mpr (he p h)) hc
  let g (p : ℂ × ℂ) := (u*p.1,v*p.2)
  have hi : Function.Injective g := by
    intro p q h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact Prod.ext (mul_left_cancel₀ hu h₁) (mul_left_cancel₀ hv h₂)
  rw [← card_image_of_injective S hi]
  apply torsion_rotated_twice (e:=e) hm (inv_ne_zero hu) hz (div_ne_zero hd hv)
    (mul_ne_zero hf hv) hD
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (hs q hq).1
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact (hs q hq).2
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  simp only [g,inv_inv]
  field_simp
  linear_combination he q hq

end Directions.Biquad
