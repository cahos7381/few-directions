module

public import Directions.NearMinimum.LowRowsSix

/-!
# Separation under cubing and quadratic vanishing
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Floor

open scoped Classical Pointwise ComplexConjugate
open Views Views.Spread Observers LinearBound Corners Board
variable {P : Finset ℂ} {J : Finset ℕ} {T : ℕ → Tri} {n m k t d j l r s : ℕ}
    {X Y A V W R U B Q : Finset ℂˣ} {x y z a b c u v w : ℂˣ}

def raised (A : Finset ℂˣ) (j : ℕ) := A.image (fun a : ℂˣ => (a:ℂ)^j)

theorem mem_raised {p : ℂ} : p∈raised A j ↔ ∃ a∈A, (a:ℂ)^j=p := mem_image

theorem raised_one (A : Finset ℂˣ) : (raised A 1).card=A.card := by
  simpa [raised,coords] using card_coords A

theorem coprime_sep (hc : j.Coprime m) (he : (a:ℂ)^m=(b:ℂ)^m)
    (ht : (a:ℂ)^j=(b:ℂ)^j) : a=b := by
  have hd : (a/b)^m=1 := by
    rw [div_pow,div_eq_one]
    exact Units.ext (by simpa using he)
  have ht' : (a/b)^j=1 := by
    rw [div_pow,div_eq_one]
    exact Units.ext (by simpa using ht)
  have hg := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one ht') (orderOf_dvd_of_pow_eq_one hd)
  rw [hc.gcd_eq_one] at hg
  exact div_eq_one.mp (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hg))

theorem cube_sep (hc : ¬3∣m) (he : (a:ℂ)^m=(b:ℂ)^m)
    (ht : (a:ℂ)^3=(b:ℂ)^3) : a=b := by
  exact coprime_sep (Nat.prime_three.coprime_iff_not_dvd.mpr hc) he ht

theorem raised_three (hc : ¬3∣m) (he : ∀ a∈A, ∀ b∈A, (a:ℂ)^m=(b:ℂ)^m) :
    (raised A 3).card=A.card :=
  card_image_iff.mpr fun _ ha _ hb => cube_sep hc (he _ ha _ hb)

theorem force_quad {t x w : ℂ} (ha : 2<(raised A j).card)
    (he : ∀ a∈A, w-(a:ℂ)^j*x+((a:ℂ)^j)^2*t=0) : t=0 ∧ x=0 ∧ w=0 := by
  have hp (p) (h : p∈raised A j) : t*p^2+(-x)*p+w=0 := by
    obtain ⟨a,hm,rfl⟩ := mem_raised.mp h
    linear_combination he _ hm
  obtain ⟨u,hu,v,hv,y,hy,huv,huy,hvy⟩ := two_lt_card.mp ha
  simpa only [neg_eq_zero] using Grid.quadratic_vanish huv huy hvy (hp _ hu) (hp _ hv) (hp _ hy)

theorem force_third (hv : V.card=3) (ha : 2<(raised A 3).card)
    (ht : powerSum V 1=0) {w x : ℂ}
    (he : ∀ a∈A, w-(a:ℂ)^3*x+((a:ℂ)^3)^2*powerSum V 3=0) : False := by
  have hz := (force_quad ha he).1
  rw [third_eq hv ht] at hz
  exact mul_ne_zero (by norm_num) (mass_ne V) hz

end CompleteViews.Floor

end Directions
