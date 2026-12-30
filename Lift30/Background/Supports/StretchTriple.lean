module

public import Lift30.Background.Supports.StretchHeavy

/-!
# Mirror pairs that must give three representations of one quotient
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
variable {c d p q u' v' : G}
variable (f : Focus A k c)
include f

theorem Focus.partner (hx : x∈endpoints A c) (hy : y∈paired A c) (hz : z∈A)
    (hne : y≠z) (he : y*z=x*x) : y=c/x ∨ z=c/x := by
  obtain ⟨ha,hb⟩ := paired_mem.mp (mate_mem.mp hx).1
  obtain ⟨hh,hv⟩ := paired_mem.mp hy
  by_contra! hn
  have ht : y≠x := by rintro rfl;exact hne (mul_left_cancel he.symm)
  have hu : z≠x := by rintro rfl;exact hne (mul_right_cancel he)
  have h₁ : c/y≠x := fun hh' => hn.1 (by rw [←hh',div_div_cancel])
  have h₂ : x*(c/y)=z*(c/x) := by
    rw [←mul_div_assoc,←mul_div_assoc,div_eq_div_iff_mul_eq_mul]
    rw [mul_right_comm,←he,mul_right_comm z c,mul_comm z y]
  have h₃ : z≠c/y := by
    intro hz'
    exact (mate_mem.mp hx).2 (by rw [←he,hz',mul_div_cancel])
  have hl := f.cross ha hv hz hb (Ne.symm h₁) hn.2 hu h₃ h₂
  exact ht (mul_right_cancel ((mul_div_cancel y c).trans hl.symm))

theorem Focus.rate (hx : x∈endpoints A c) : x/(c/x)*(x/(c/x))≠1 := by
  intro h
  rw [div_mul_div_comm,div_eq_one] at h
  obtain ⟨ha,hb⟩ := paired_mem.mp (mate_mem.mp hx).1
  exact nonfixed hx (f.square ha hb (mate_mem.mp hx).2 h)

theorem Focus.triple (hx : x∈endpoints A c) (hy : y∈paired A c)
    (he : c/x*y=x*x) (hne : c/x≠y) : x/(c/x)∈heavy A := by
  obtain ⟨ha,hb⟩ := paired_mem.mp (mate_mem.mp hx).1
  obtain ⟨hh,hv⟩ := paired_mem.mp hy
  have ht : y≠x := by rintro rfl;exact (nonfixed hx).symm (mul_right_cancel he)
  have h₁ : y/x=x/(c/x) := div_eq_div_iff_mul_eq_mul.mpr (by rw [mul_comm,he])
  have h₂ : c/x/(c/y)=x/(c/x) := (cross_ratio ..).trans h₁
  exact mem_filter.mpr ⟨div_mem_div ha hb,f.rate hx,
    two_lt_card.mpr ⟨y,trace hh ha h₁,x,trace ha hb rfl,c/x,trace hb hv h₂,
      ht,hne.symm,nonfixed hx⟩⟩

end Pressure

end Directions
