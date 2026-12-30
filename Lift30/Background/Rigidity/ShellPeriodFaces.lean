module

public import Lift30.Background.Rigidity.ShellPeriodRays

/-!
# Comparison of the six two-coordinate shifts at the ends of an edge
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B T V : Finset G}
  {x y z a b c : G} {n k l p i j N r : ℕ}
variable {f g : FieldFn G}
variable {u v : FieldFn G} {C : Set (Grid r)}
variable {d : G}

def face (f : FieldFn G) (x a b : G) := f (x/a^5/b^5)

omit [DecidableEq G] in
theorem face_comm (f : FieldFn G) (x a b : G) : face f x a b=face f x b a := by
  rw [face,div_right_comm,face]

variable (s : ShellSet V) (h : Perfect (restricted V) f)
include s h

theorem double_step (x : G) (ha : a∈V) : f (x/a^5/a^5)=f x := by
  rw [div_div,←pow_add]
  exact period_ten s h x ha

theorem side (j : Four V a b c d) (x : G) :
    (5:ℤ) ∣ f x+4*(face f x a b+face f x a c+face f x a d+
                        face f x b c+face f x b d+face f x c d) := by
  have hb (x : G) {z} (hz : z∈V) : scan V 5 f (x/z^10)=scan V 5 f x := by
    rw [scan_apply,scan_apply]
    refine sum_congr rfl (fun a _ => ?_)
    rw [div_right_comm,period_ten s h _ hz]
  have hh := count_five s h x
  rw [fold_pairs j hb] at hh
  simp only [fold_pairs j (g:=f) (fun y _ hy => period_ten s h y hy),
    double_step s h _ j.first,double_step s h _ j.next,
    double_step s h _ j.third,double_step s h _ j.last] at hh
  have he (a b) : f (x/a^5/b^5)=face f x a b := rfl
  simp only [he,face_comm f x b a,face_comm f x c a,face_comm f x c b,
    face_comm f x d a,face_comm f x d b,face_comm f x d c] at hh
  have ht := divisible s h x
  omega

theorem face_opposite (ha : a∈V) (x b c : G) :
    face f (x/a^5/b^5) a c=face f x b c := by
  have he : x/a^5/b^5/a^5/c^5=x/b^5/c^5/a^5/a^5 := by
    simp only [div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  rw [face,he,double_step s h _ ha,face]

theorem face_match (j : Four V a b c d) (x : G) : face f x a b=f x := by
  have hv := side s h j x
  have he := side s h j (x/a^5/b^5)
  rw [face_opposite s h j.first,show face f x b b=f x from double_step s h x j.next] at he
  have h₁ (c) : face f (x/a^5/b^5) b c=face f x a c := by
    rw [div_right_comm x,face_opposite s h j.next]
  rw [face_opposite s h j.first,face_opposite s h j.first,h₁,h₁] at he
  have ht : f (x/a^5/b^5)=face f x a b := rfl
  rw [ht] at he
  have hu (y e l : G) : 0≤face f y e l ∧ face f y e l≤1 := ⟨h.pos _,h.at_most _⟩
  have := hu x a b
  have hl : (5:ℤ) ∣ 3*(face f x a b-f x)+4*(face f x c d-face f (x/a^5/b^5) c d) := by
    convert dvd_sub hv he using 1
    ring
  have := hu x c d
  have := hu (x/a^5/b^5) c d
  have := h.pos x
  have := h.at_most x
  clear hv he ht
  omega

theorem period_root (x : G) (hz : z∈restricted V) : f (x/z^5)=f x := by
  obtain ⟨a,ha,b,hb,hn,rfl⟩ := mem_restricted.mp hz
  by_cases hm : a=b⁻¹
  · rw [hm,inv_mul_cancel,one_pow,div_one]
  obtain ⟨c,d,j⟩ := complete s (shell_limit s h).1 ha hb hn hm
  rw [mul_pow,div_mul_eq_div_div]
  exact face_match s h j x

end Shell.Flow

end Directions
