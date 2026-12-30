module

public import Lift30.Background.Groups.WeightReflect

/-!
# How an endpoint can realize the tangent at another endpoint
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Energy Incidence
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q b' a' : G}

omit [DecidableEq G] in
theorem cross_ratio (c x y : G) : c/x/(c/y)=y/x := by
  rw [div_div_div_comm,div_self',one_div,inv_div]

theorem nonfixed (hx : x∈endpoints A c) : x≠c/x := by
  intro he
  exact (mate_mem.mp hx).2 ((div_eq_iff_eq_mul.mp he.symm).symm)

theorem Small.same_square (h : Small A) (hx : x∈endpoints A c) (hy : y∈endpoints A c)
    (he : x*x=y*y) : y=x ∨ y=c/x := by
  by_cases hn : y=x
  · exact .inl hn
  obtain ⟨h₁,h₂⟩ := paired_mem.mp (mate_mem.mp hx).1
  obtain ⟨h₃,h₄⟩ := paired_mem.mp (mate_mem.mp hy).1
  have hv : x/y=y/x := div_eq_div_iff_mul_eq_mul.mpr he
  have hu := h.force (trace h₁ h₃ hv) (trace h₃ h₁ rfl) (trace h₂ h₄ (cross_ratio ..))
    (div_ne_one_of_ne hn) (Ne.symm hn) (nonfixed hx)
  exact .inr hu

theorem Small.partner (h : Small A) (hx : x∈endpoints A c) (hy : y∈paired A c)
    (hz : z∈A) (hn : y≠z) (he : y*z=x*x) : y=c/x := by
  obtain ⟨h₁,h₂⟩ := paired_mem.mp (mate_mem.mp hx).1
  obtain ⟨h₃,h₄⟩ := paired_mem.mp hy
  have ht : y≠x := by
    rintro rfl
    exact hn (mul_left_cancel he.symm)
  have hv : x/z=y/x := div_eq_div_iff_mul_eq_mul.mpr he.symm
  exact h.force (trace h₁ hz hv) (trace h₃ h₁ rfl) (trace h₂ h₄ (cross_ratio ..))
    (div_ne_one_of_ne ht) (Ne.symm ht) (nonfixed hx)

end Pressure

end Directions
