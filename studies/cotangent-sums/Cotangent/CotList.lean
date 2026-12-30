/-
Few Directions Project. Apache-2.0.
-/
module

public import Cotangent.CotFinite

/-!
# Four rational pairs of sum two and their reflections
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate

namespace Cotangent

open Chord Polar
variable {p x y z w t u v a b c : ℂ} {V : Finset ℂ} {m h n j : ℕ}

open Real (pi)

def positive : Finset (ℚ × ℚ) :=
  {(1/4,1/4),(1/12,5/6),(1/6,5/12),(1/8,5/8)}

def reflect (q : ℚ × ℚ) : ℚ × ℚ := (1-q.2,1-q.1)

def negative : Finset (ℚ × ℚ) := positive.image reflect

theorem card_positive : positive.card = 4 := by norm_num [positive,card_insert_of_notMem]
theorem card_negative : negative.card = 4 := by
  have hi : Function.Involutive reflect := by intro q;simp [reflect]
  rw [negative,card_image_of_injective _ hi.injective,card_positive]

theorem reflect_mem {c : ℝ} {q : ℚ × ℚ} (hq : q∈solutions c) :
    reflect q ∈ solutions (-c) := by
  obtain ⟨ha,hb,hc,hd⟩ := hq
  refine ⟨sub_pos.mpr hc,sub_le_sub_left hb 1,sub_lt_self _ ha,?_⟩
  simp only [reflect,Rat.cast_sub,Rat.cast_one,mul_sub,mul_one,Real.cot_eq_cos_div_sin,
    Real.cos_pi_sub,Real.sin_pi_sub]
  rw [←hd,Real.cot_eq_cos_div_sin,Real.cot_eq_cos_div_sin]
  ring

private theorem two_of_sin (x y : ℝ) (hx : 0<x) (hx' : x<pi) (hy : 0<y) (hy' : y<pi)
    (he : Real.sin (x+y) = 2*Real.sin x*Real.sin y) :
    Real.cot x + Real.cot y = 2 := by
  have hs := (Real.sin_pos_of_pos_of_lt_pi hx hx').ne'
  have ht := (Real.sin_pos_of_pos_of_lt_pi hy hy').ne'
  rw [Real.cot_eq_cos_div_sin,Real.cot_eq_cos_div_sin]
  rw [Real.sin_add] at he
  field_simp
  linear_combination he

theorem positive_subset : (positive:Set _) ⊆ solutions 2 := by
  intro q hq
  have hπ := Real.pi_pos
  change q∈positive at hq
  simp only [positive,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl
  · norm_num [solutions]
    rw [show pi*(1/4)=pi/4 by ring,Real.cot_eq_cos_div_sin,Real.cos_pi_div_four,
      Real.sin_pi_div_four,div_self (by positivity)]
    norm_num
  · norm_num [solutions]
    apply two_of_sin <;> try linarith
    rw [show pi*(5/6)=pi-pi/6 by ring,
      show pi*(1/12)+(pi-pi/6)=pi-pi*(1/12) by ring,
      Real.sin_pi_sub,Real.sin_pi_sub,Real.sin_pi_div_six]
    ring
  · norm_num [solutions]
    apply two_of_sin <;> try linarith
    rw [show pi*(1/6)+pi*(5/12)=pi-pi*(5/12) by ring,
      show pi*(1/6)=pi/6 by ring,Real.sin_pi_sub,Real.sin_pi_div_six]
    ring
  · norm_num [solutions]
    apply two_of_sin <;> try linarith
    rw [show pi*(1/8)+pi*(5/8)=pi-pi/4 by ring,
      show pi*(5/8)=pi*(1/8)+pi/2 by ring,Real.sin_pi_sub,Real.sin_add_pi_div_two,
      ←Real.sin_two_mul,show 2*(pi*(1/8))=pi/4 by ring]

theorem negative_subset : (negative:Set _) ⊆ solutions (-2) := by
  intro q hq
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hq
  exact reflect_mem (positive_subset hr)

end Cotangent
