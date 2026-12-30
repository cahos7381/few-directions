module

public import Lift30.Background.Structure.PolarSmall

/-!
# An antipodal pair of secant endpoints excludes any third secant
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord Solo

variable {p x y z a b t : ℂ} {h : ℕ}

theorem split_fourth (ha : a^4 = 1) (hx : x^2 = -1) :
    a = 1 ∨ a = -1 ∨ a = x ∨ a = -x := by
  rw [show 4=2*2 by decide,pow_mul,←one_pow 2 (M := ℂ),sq_eq_sq_iff_eq_or_eq_neg] at ha
  rcases ha with ha|ha
  · rw [←one_pow 2 (M := ℂ),sq_eq_sq_iff_eq_or_eq_neg] at ha
    tauto
  rw [←hx,sq_eq_sq_iff_eq_or_eq_neg] at ha
  tauto

theorem four_chord (hh : 0 < h) (he : Even h) (hp : ‖p‖ ≠ 1) (ht : Touch p 1)
    (hx : x^2 = -1) (hs : Offset (p-1)) (hb : b ∈ roots h)
    (hc : Through p a b) (hn : a ≠ b) (ha : a^4 = 1) :
    a = x ∨ a = -x ∨ b = x ∨ b = -x := by
  rcases split_fourth ha hx with rfl|rfl|h|h
  · exact (hn (through_unique hp norm_one ht hc)).elim
  · have h : b^4 = 1 := by
      apply hs.minus hh he hb
      unfold Through at hc
      unfold Touch at ht
      linear_combination hc + b*ht
    rcases split_fourth h hx with rfl|rfl|h|h
    · exact (hn (through_unique hp norm_one hc.swap ht)).elim
    · exact (hn rfl).elim
    all_goals tauto
  all_goals tauto

theorem no_third_one (hh : 0 < h) (he : Even h) (hp : ‖p‖ ≠ 1)
    (ht : Touch p 1) (hx : x ∈ roots h) (hy : y ∈ roots h) (hz : z ∈ roots h)
    (hf : Through p x y) (hg : Through p (-x) z) (hxy : x ≠ y) (hxz : -x ≠ z)
    (hn : y ≠ -x) (ha : a ∈ roots h) (hb : b ∈ roots h) (hc : Through p a b) (hne : a ≠ b) :
    a = x ∨ a = -x ∨ b = x ∨ b = -x := by
  have hw := antipodal_angle hh he hx hy hz hp ht hf hg hxy hxz hn
  have hs := offset hf hg ht hw (chain_product hh he hy hz hf hg ht hw) hp
  have h₁ : (1-a)*(1-b) = (p-1)*(a*b-1) := by
    unfold Through at hc
    unfold Touch at ht
    linear_combination hc - a*b*ht
  rcases hs.fourth hh ha hb h₁ with h|h
  · exact four_chord hh he hp ht hw hs hb hc hne h
  have := four_chord hh he hp ht hw hs ha hc.swap hne.symm h
  tauto

theorem no_third (hh : 0 < h) (he : Even h) (hp : ‖p‖ ≠ 1) (ht : t ∈ roots h)
    (ht' : Touch p t) (hx : x ∈ roots h) (hy : y ∈ roots h) (hz : z ∈ roots h)
    (hf : Through p x y) (hg : Through p (-x) z) (hxy : x ≠ y) (hxz : -x ≠ z)
    (hn : y ≠ -x) (ha : a ∈ roots h) (hb : b ∈ roots h) (hc : Through p a b) (hne : a ≠ b) :
    a = x ∨ a = -x ∨ b = x ∨ b = -x := by
  have hu := unit_ne (roots_unit hh ht)
  have hi := inv_mem_roots hh ht
  have hv := roots_unit hh hi
  have rot {u : ℂ} (h : u ∈ roots h) := mul_mem_roots hh hi h
  have inj := mul_right_injective₀ (unit_ne hv)
  have hf' := rotate_through hv hf
  have hg' := rotate_through hv hg
  have hj := rotate_through hv (show Through p t t from ht')
  rw [inv_mul_cancel₀ hu] at hj
  rw [mul_neg] at hg'
  have h₁ : -(t⁻¹*x) ≠ t⁻¹*z := by rw [←mul_neg];exact inj.ne hxz
  have h₂ : t⁻¹*y ≠ -(t⁻¹*x) := by rw [←mul_neg];exact inj.ne hn
  have hs := no_third_one hh he (by rw [norm_mul,hv,one_mul];exact hp) hj
    (rot hx) (rot hy) (rot hz) hf' hg' (inj.ne hxy) h₁ h₂
    (rot ha) (rot hb) (rotate_through hv hc) (inj.ne hne)
  simpa only [←mul_neg,inj.eq_iff] using hs

end Polar

end Directions
