module

public import Addenda.Asymptotics.BadPath

/-!
# The doubled vertex may coincide with either of the other two
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Tangencies

open Atoms Frequency
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a b c : Mark} {W : ℂ → ℕ}

def multiplicity (x y z t : ℂ) : ℕ :=
  (if x = t then 2 else 0) + (if y = t then 1 else 0) + (if z = t then 1 else 0)

theorem positive (ht : t ∈ ({x,y,z} : Finset ℂ)) : 0 < multiplicity x y z t := by
  simp only [mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl|rfl <;> simp only [multiplicity,↓reduceIte] <;> omega

theorem mass (x y z : ℂ) :
    ∑ i ∈ marks {x,y,z}, multiplicity x y z i.1 = 8 := by
  rw [marks,sum_product]
  simp only [Fintype.sum_bool,←two_mul,←mul_sum]
  simp [multiplicity,sum_add_distrib]

theorem weighted (x y z : ℂ) (f : ℂ → ℂ) :
    ∑ t ∈ ({x,y,z} : Finset ℂ), (multiplicity x y z t : ℂ)*f t = 2*f x+f y+f z := by
  simp [multiplicity,add_mul,sum_add_distrib,ite_mul]

theorem full (_hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (he : vertexSum x x y z p = 0) :
    ∑ i ∈ marks {x,y,z}, bill p (x^2*y*z) (multiplicity x y z) i = 0 := by
  let f (t : ℂ) := p*t + x^2*y*z/t
  have hf (t : ℂ) (_ : t ∈ ({x,y,z} : Finset ℂ)) :
      ∑ b : Bool, bill p (x^2*y*z) (multiplicity x y z) (t,b) =
        (multiplicity x y z t : ℂ)*f t := by
    rw [Fintype.sum_bool]
    simp [f,bill,Atoms.val,mon,mul_add]
  rw [marks,sum_product,sum_congr rfl hf,weighted]
  unfold f
  unfold vertexSum at he
  field_simp
  linear_combination he

end Tangencies

end Trace

end Directions
