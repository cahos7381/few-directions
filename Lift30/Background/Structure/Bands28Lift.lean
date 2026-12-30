module

public import Directions.Conic.JamisonLayers

/-!
# Arbitrary polygonal layers and a direction test after deletions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

/-- Removing fewer than half a layer, with room for the two square roots. -/
structure Packed (S X : Finset ℂ) (h : ℕ) : Prop where
  unit : UnitSet X
  inside : S ⊆ Phase.lift h X
  dense : 2*((Phase.lift h X).card-S.card)+2<h

/-- Constancy of a power is independent of a common rotation. -/
def SamePower (X : Finset ℂ) (m : ℕ) : Prop :=
  ∀ x∈X, ∀ y∈X, x^m = y^m

namespace Packed

variable (s : Packed S X h)
include s

theorem pos : 0<h := by have := s.dense; omega

theorem norm : UnitSet S := fun _ ha => s.unit.lifted s.pos _ (s.inside ha)

theorem size : S.card ≤ X.card*h := by
  simpa only [card_lift s.pos s.unit] using card_le_card s.inside

theorem budget : 2*(X.card*h-S.card)+2<h := by
  simpa only [card_lift s.pos s.unit] using s.dense

theorem coset (hx : x ∈ X) (hy : y ∈ X) (ht : t^h=x*y) :
    t ∈ products S := by
  have hn := unit_ne (s.unit _ hx)
  have ht₀ : t≠0 := by
    intro h₀
    exact (mul_ne_zero hn (unit_ne (s.unit _ hy))) (ht.symm.trans
      (by rw [h₀, zero_pow s.pos.ne']))
  obtain ⟨a,ha⟩ := root_exists s.pos hn
  have ha₀ : a≠0 := by
    intro h₀
    exact hn (by rw [←ha,h₀,zero_pow s.pos.ne'])
  let Z := fun z : ℂ => a*z
  let W := fun z : ℂ => t/(a*z)
  have hi : Function.Injective Z := mul_right_injective₀ ha₀
  have hw : Function.Injective W := by
    intro u v he
    apply hi
    apply inv_injective
    apply mul_left_cancel₀ ht₀
    simpa only [W,Z,div_eq_mul_inv] using he
  have he : (Phase.lift h X).card = S.card + ((Phase.lift h X).card - S.card) :=
    (Nat.add_sub_of_le (card_le_card s.inside)).symm
  refine find_pair (Z:=Z) (W:=W) hi.injOn hw.injOn ?_ ?_ ?_ s.inside he s.dense s.norm
  · intro z hz
    rw [mem_lift s.pos,show Z z=a*z from rfl,mul_pow,ha,(mem_roots s.pos).mp hz,mul_one]
    exact hx
  · intro z hz
    rw [mem_lift s.pos,show W z=t/(a*z) from rfl,div_pow,ht,mul_pow,ha,
      (mem_roots s.pos).mp hz,mul_one,mul_div_cancel_left₀ _ hn]
    exact hy
  intro z hz
  exact mul_div_cancel₀ t (mul_ne_zero ha₀ (unit_ne (roots_unit s.pos hz)))

theorem labels : products S = Phase.lift h (X*X) := by
  ext z
  rw [mem_lift s.pos]
  constructor
  · intro hz
    obtain ⟨u,hu,v,hv,-,rfl⟩ := (mem_products s.norm).mp hz
    rw [mul_pow]
    exact mul_mem_mul ((mem_lift s.pos).mp (s.inside hu)) ((mem_lift s.pos).mp (s.inside hv))
  intro hz
  obtain ⟨x,hx,y,hy,he⟩ := mem_mul.mp hz
  exact s.coset hx hy he.symm

theorem codes_eq : codes S = (Phase.lift h (X*X)).image (-·) := by
  rw [←s.labels,products,image_image]
  simp

theorem count : (codes S).card = (X*X).card*h := by
  rw [←prod_card,s.labels,card_lift s.pos (s.unit.prod s.unit)]

theorem project (hx : x∈X) (hy : y∈X)
    (hc : ∀ z∈products S, z^m=c) :
    ∃ q, m=h*q ∧ (x*y)^q=c := by
  obtain ⟨t,ht⟩ := root_exists s.pos (mul_ne_zero (unit_ne (s.unit _ hx)) (unit_ne (s.unit _ hy)))
  have hp : IsPrimitiveRoot (cexp (2*Real.pi*Complex.I/h)) h :=
    isPrimitiveRoot_exp h s.pos.ne'
  have hn := unit_ne ((s.unit.prod s.unit).lifted s.pos t ((mem_lift s.pos).mpr
    (ht.symm ▸ mul_mem_mul hx hy)))
  have hd := hc _ (s.coset hx hy ht)
  have he := hc _ (s.coset hx hy
    (show (cexp (2*Real.pi*Complex.I/h)*t)^h=x*y by rw [mul_pow,hp.pow_eq_one,one_mul,ht]))
  rw [mul_pow,←hd] at he
  obtain ⟨q,hq⟩ := hp.dvd_of_pow_eq_one m
    (mul_right_cancel₀ (pow_ne_zero _ hn) (he.trans (one_mul _).symm))
  exact ⟨q,hq,by rw [←ht,←pow_mul,←hq,hd]⟩

theorem order (he : P.image F=S) (hn : 5≤P.card) (hm : 0<m) :
    FitsOrder P m ↔ ∃ q, m=h*q ∧ SamePower X q := by
  have hs : S.card=P.card := he ▸ card_image_of_injective _ F.injective
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<S.card by omega)
  have ha := (mem_lift s.pos).mp (s.inside hu)
  constructor
  · intro hf
    obtain ⟨c,hc⟩ := powers_constant (F:=F) (by rw [he];exact s.norm) hn hm hf
    rw [he] at hc
    obtain ⟨q,hq,-⟩ := s.project ha ha hc
    refine ⟨q,hq,fun x hx y hy => ?_⟩
    obtain ⟨i,hi,hu₁⟩ := s.project ha hx hc
    obtain ⟨j,hj,hu₂⟩ := s.project ha hy hc
    obtain rfl : i=q := Nat.mul_left_cancel s.pos (hi.symm.trans hq)
    obtain rfl : j=i := Nat.mul_left_cancel s.pos (hj.symm.trans hi)
    rw [mul_pow] at hu₁ hu₂
    exact mul_left_cancel₀ (pow_ne_zero _ (unit_ne (s.unit _ ha))) (hu₁.trans hu₂.symm)
  rintro ⟨q,hq,ht⟩
  have hu₀ := unit_ne (s.norm _ hu)
  refine ⟨F.trans (multiplyBy u⁻¹ (inv_ne_zero hu₀)), ?_⟩
  intro z hz
  obtain ⟨a,ha',rfl⟩ := mem_image.mp hz
  have hw := ht _ ha _ ((mem_lift s.pos).mp (s.inside (he.subset (mem_image_of_mem _ ha'))))
  rw [←pow_mul,←pow_mul,←hq] at hw
  rw [mem_roots hm]
  change (u⁻¹*F a)^m=1
  rw [mul_pow,inv_pow,←hw,inv_mul_cancel₀ (pow_ne_zero _ hu₀)]

end Packed

end Bands
end Directions
