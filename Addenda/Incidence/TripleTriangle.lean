module

public import Addenda.Incidence.TripleChoice

/-!
# Two companions of a vertex in a centred equilateral triangle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound
variable {p r : ℂ}

namespace Triple

open Atoms Frequency

variable {K : ℕ} {i j : Mark} {S T : Finset Mark} {f g : ℂ}

def cube := Apex.edge 3

theorem primitive : IsPrimitiveRoot cube 3 := Apex.edge_root (by decide)
theorem cube_pow : cube ^ 3 = 1 := primitive.pow_eq_one
theorem cube_ne : cube ≠ 1 := primitive.ne_one (by decide)
theorem cube_nz : cube ≠ 0 := primitive.ne_zero (by decide)

theorem cube_sum : 1 + cube + cube^2 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr cube_ne)
  linear_combination cube_pow

theorem cube_sq : cube^2 ≠ 1 := by
  intro e
  exact absurd ((primitive.pow_eq_one_iff_dvd 2).mp e) (by decide)

theorem cube_diff : cube ≠ cube^2 := by
  intro h
  have e := cube_pow
  rw [pow_succ,h.symm,←pow_two] at e
  exact cube_sq e

theorem cube_in (hh : 0 < h) (ht : 3 ∣ h) : cube ∈ roots h :=
  (mem_roots hh).mpr ((primitive.pow_eq_one_iff_dvd h).mpr ht)

def satellites (a : ℂ) : Finset ℂ := {cube*a,cube^2*a}
def triangle (a : ℂ) : Finset ℂ := insert a (satellites a)
def spin (p a : ℂ) := -(a^3)/p
def first (p a : ℂ) := insert (spin p a) (triangle a)
def second (p x : ℂ) := insert x (insert (spin p x) (satellites (p/x)))

theorem triangle_prod (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (he : a+b+c = 0) : b*c = a^2 := by
  have hf := congrArg (starRingEnd ℂ) he
  simp only [map_add,map_zero] at hf
  linear_combination a*b*c*hf - a*he - b*c*unit_conj ha - a*c*unit_conj hb - a*b*unit_conj hc

theorem companions (he : a+b+c = 0) (hp : b*c = a^2) :
    ({b,c} : Finset ℂ) = satellites a := by
  have hd : (b-cube*a)*(b-cube^2*a) = 0 := by
    linear_combination b*he - hp - a*b*cube_sum + a^2*cube_pow
  unfold satellites
  rcases mul_eq_zero.mp hd with e|e
  · have hf : c = cube^2*a := by linear_combination he-e-a*cube_sum
    rw [sub_eq_zero.mp e,hf]
  have hf : c = cube*a := by linear_combination he-e-a*cube_sum
  rw [sub_eq_zero.mp e,hf,pair_comm]

theorem sat_size (ha : a ≠ 0) : (satellites a).card = 2 :=
  card_pair fun e => cube_diff (mul_right_cancel₀ ha e)

theorem tri_size (ha : a ≠ 0) : (triangle a).card = 3 := by
  have he (x : ℂ) (hx : x ≠ 1) : a ≠ x*a := fun e => hx (by
    apply mul_right_cancel₀ ha;rw [←e,one_mul])
  rw [triangle,card_insert_of_notMem (by simp [satellites,he _ cube_ne,he _ cube_sq]),sat_size ha]

end Triple

end Trace

end Directions
