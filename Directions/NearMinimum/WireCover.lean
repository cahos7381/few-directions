module

public import Directions.NearMinimum.WireLoss

/-!
# Covering almost all ordered pairs by rich conics
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

def family (P : Finset ℂ) (r : ℕ) := P.powerset.filter fun X => Full P X ∧ r≤X.card

theorem in_family : X∈family P r ↔ Full P X ∧ r≤X.card :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1.sub,h⟩⟩

def covered (P : Finset ℂ) (r : ℕ) := (family P r).biUnion fun X => X ×ˢ X

theorem coverage (hP : Regular P) (hm : (slopeSet P).card≤P.card+k) (hr : 0<r) (hr' : r≤P.card) :
    P.card^2 ≤ (covered P r).card + 100*r*(P.card*(k+10)) := by
  let I := range (P.card-r)
  let hits (s : ℕ) := P.filter fun p => whole P s r p
  let f (a : Sigma (fun _ : ℕ => ℂ)) := (a.2,next P (a.1+1) a.2)
  have hj : (I.sigma hits).card≤(covered P r).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨s,p⟩ he
      obtain ⟨-,hh⟩ := mem_filter.mp (mem_sigma.mp he).2
      obtain ⟨X,hx,hs,hp,hq⟩ := hP.rich hh hr
      exact mem_biUnion.mpr ⟨X,in_family.mpr ⟨hx,hs⟩,mem_product.mpr ⟨hp,hq⟩⟩
    rintro ⟨s,p⟩ hs ⟨t,q⟩ ht he
    obtain ⟨-,hp⟩ := mem_filter.mp (mem_sigma.mp hs).2
    obtain ⟨-,hq⟩ := mem_filter.mp (mem_sigma.mp ht).2
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show (p,next P (s+1) p)=(q,next P (t+1) q) from he)
    subst q
    have h₁ : Edge P (s+1) p (next P (s+1) p) := (hp 0 hr).vertical (by decide : 1<6)
    have h₂ : Edge P (t+1) p (next P (t+1) p) := (hq 0 hr).vertical (by decide : 1<6)
    rw [e₂] at h₁
    exact congrArg (fun i => (⟨i,p⟩ : Sigma (fun _ : ℕ => ℂ))) (Nat.add_right_cancel (h₁.index h₂))
  have he : (I.sigma hits).card + ∑ s∈I,(damaged P r s).card=(P.card-r)*P.card := by
    rw [card_sigma,←sum_add_distrib]
    have h (s) (_ : s∈I) : (hits s).card+(damaged P r s).card=P.card :=
      card_filter_add_card_filter_not (fun p => whole P s r p)
    rw [sum_congr rfl h,sum_const,smul_eq_mul,card_range]
  have hl := loss hP hm hr'
  have hh : r*P.card≤r*(P.card*(k+10)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  rw [Nat.sub_mul,←sq] at he
  unfold I at he hj
  rw [mul_assoc 100]
  rw [mul_assoc 99] at hl
  omega

theorem cover_square (P : Finset ℂ) (r : ℕ) :
    (covered P r).card≤∑ X∈family P r, X.card^2 := by
  simpa only [covered,card_product,sq] using
    card_biUnion_le (s:=family P r) (t:=fun X => X ×ˢ X)

end Wiring

end Directions
