module

public import Addenda.Incidence.TripleWindow

/-!
# Separation of the three directions in the two families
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

def free (x p : ℂ) : Prop := ¬ bounded x p 12

theorem free.avoid (ha : free a p) (hk : k ∣ 12) : (a^2)^k ≠ p^k :=
  fun e => ha (bounded.raise e hk)

theorem free.six (ha : free a p) : a^6 ≠ p^3 := by
  rw [show 6 = 2*3 by decide,pow_mul]
  exact ha.avoid (by decide)

theorem free.spin_ne (ha : free a p) (hn : a ≠ 0) (hp : p ≠ 0) : (spin p a)^6 ≠ a^6 := by
  intro he
  apply ha.avoid (k := 6) (by decide)
  rw [spin,div_pow,Even.neg_pow (by decide : Even 6),←pow_mul,div_eq_iff (pow_ne_zero _ hp)] at he
  apply mul_left_cancel₀ (pow_ne_zero 6 hn)
  rw [←he];ring

theorem free.inv_ne (ha : free a p) (hn : a ≠ 0) : (p/a)^6 ≠ a^6 := by
  intro he
  apply ha.avoid (k := 6) (by decide)
  rw [div_pow,div_eq_iff (pow_ne_zero _ hn)] at he
  rw [he];ring

theorem free.third_ne (ha : free a p) (hn : a ≠ 0) (hp : p ≠ 0) : (spin p a)^6 ≠ (p/a)^6 := by
  intro he
  apply ha.avoid (k := 12) (by decide)
  rw [spin,div_pow,Even.neg_pow (by decide : Even 6),div_pow,
    div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hn)] at he
  linear_combination he

theorem sat_six (hx : x ∈ satellites a) : x^6 = a^6 := by
  rw [show 6 = 3*2 by decide,pow_mul,pow_mul,sat_pow hx]

theorem tri_six (hx : x ∈ triangle a) : x^6 = a^6 := by
  rw [show 6 = 3*2 by decide,pow_mul,pow_mul,tri_pow hx]

theorem free.first_size (ha : free a p) (hn : a ≠ 0) (hp : p ≠ 0) :
    (first p a).card = 4 := by
  rw [first,card_insert_of_notMem (fun hx => ha.spin_ne hn hp (tri_six hx)),tri_size hn]

theorem free.second_size (ha : free a p) (hn : a ≠ 0) (hp : p ≠ 0) :
    (second p a).card = 4 := by
  have h : a ∉ insert (spin p a) (satellites (p/a)) := by
    intro he
    rcases mem_insert.mp he with e|e
    · exact ha.spin_ne hn hp (congrArg (·^6) e.symm)
    exact ha.inv_ne hn (sat_six e).symm
  rw [second,card_insert_of_notMem h,card_insert_of_notMem (fun hx => ha.third_ne hn hp (sat_six hx)),
    sat_size (div_ne_zero hp hn)]

theorem free.first_neg (ha : free a p) (hn : a ≠ 0) (hp : p ≠ 0) :
    -(spin p a) ∉ first p a := by
  intro h
  rcases mem_insert.mp h with e|e
  · exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hn)) hp (neg_eq_self.mp e)
  apply ha.spin_ne hn hp
  simpa only [Even.neg_pow (by decide : Even 6)] using tri_six e

theorem free.second_neg (ha : free a p) (hn : a ≠ 0) (hp : p ≠ 0) :
    -a ∉ second p a := by
  intro h
  rcases mem_insert.mp h with e|e
  · exact hn (neg_eq_self.mp e)
  rcases mem_insert.mp e with e|e
  · exact ha.spin_ne hn hp (by rw [←e,Even.neg_pow (by decide : Even 6)])
  exact ha.inv_ne hn (by rw [←sat_six e,Even.neg_pow (by decide : Even 6)])

end Triple

end Trace

end Directions
