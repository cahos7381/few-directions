module

public import Lift30.Background.Orders.SightTriple

/-!
# Normalizing a pair of anchors by the quotient of their directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Sight

open scoped Classical Pointwise
open Jet
variable {P A B S T U V W : Finset ℂ} {x y z a b c d e p q u v w : ℂ}
  {h m n k j l r s t L K : ℕ} {F : PlaneMap}

def neighbors (P : Finset ℂ) (h : ℕ) (z : ℂ) :=
  P.filter (fun y => fan z y ∈ roots h)

theorem member : y∈neighbors P h z ↔ y∈P ∧ fan z y ∈ roots h := mem_filter

theorem swap : fan a b = fan b a := code_sub_swap ..

theorem other (hh : 0<h) (hy : y∈neighbors P h z) : y≠z := by
  intro e
  have ht := roots_unit hh (member.mp hy).2
  simp [fan,code,e] at ht

theorem back (hz : z∈P) (hy : y∈neighbors P h z) : z∈neighbors P h y :=
  member.mpr ⟨hz,by rw [swap];exact (member.mp hy).2⟩

theorem injective (hg : General P) (hh : 0<h) (ha : a∈P) (hs : S⊆neighbors P h a) :
    Set.InjOn (fan a) ↑S :=
  hg.fan_injective ha (hs.trans (filter_subset ..)) (fun e => other hh (hs e) rfl)

theorem rat_ne (hg : General P) (hh : 0<h)
    (ha : a∈neighbors P h z) (hb : b∈neighbors P h z) (hz : z∈P) (hd : a≠b) :
    rat a b z ≠ 1 := by
  have hn := unit_ne (roots_unit hh (member.mp (back hz hb)).2)
  rw [rat,Ne,div_eq_one_iff_eq hn,swap (a:=a),swap (a:=b)]
  exact fun e => hd (injective hg hh hz (Subset.refl _) ha hb e)

def magnify (a b u : ℂ) := (1-u)/(conj b-conj a)

def locate (a b u x : ℂ) := (u*b-a)/(conj b-conj a) + magnify a b u*x

def special (a b c x : ℂ) :=
  locate a b (rat a b x) c = 0 ∨ ‖locate a b (rat a b x) c‖=1

theorem gap (hd : a≠b) : conj b-conj a ≠ 0 :=
  by rw [←map_sub,map_ne_zero]; exact sub_ne_zero.mpr hd.symm

theorem magnify_ne (hd : a≠b) (hu : u≠1) : magnify a b u ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr hu.symm) (gap hd)

theorem locate_eq (hd : a≠b) (hb : fan b x ≠ 0) (hr : rat a b x=u) :
    locate a b u x = fan a x := by
  have he := (div_eq_iff hb).mp hr
  unfold locate magnify
  field_simp [gap hd]
  linear_combination u*basic b x - basic a x + (conj x-conj b)*he

theorem locate_fan (a b u c x : ℂ) :
    fan (locate a b u c) (locate a b u x) = code (magnify a b u) * fan c x := by
  rw [fan,fan,locate,locate,add_sub_add_left_eq_sub,←mul_sub,code_mul]

theorem unit_code (hx : x≠0) : ‖Directions.code x‖ = 1 := by
  rw [code,norm_div,norm_conj,div_self (norm_ne_zero_iff.mpr hx)]

end Sight

end Directions
