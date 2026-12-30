/-
Few Directions Project. Apache-2.0.
-/
module

public import CotTrio.EvenAngle

/-!
# Ruling out the degenerate subtraction by algebraic integrality
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cotangent
open Chord Polar

variable {p x y z w t u v : ℂ} {V : Finset ℂ} {m h n j : ℕ}

namespace EvenStep
variable {a b c d e f A B C T Z : ℂ}

theorem integral_half (hh : 0<h) (hx : x∈roots h)
    (hz : IsIntegral ℤ z) (he : 1-x=2*z) : x^2=1 := by
  by_contra hn
  obtain ⟨n,h₁,u,h₂,h₃⟩ := clears (Or.inl rfl) hh ((mem_roots hh).mp hx) hn
  rw [he] at h₃
  have h : (n:ℂ)/2=z^2*u := by linear_combination -h₃/4
  exact odd_half h₁ (by rw [h];exact (hz.pow 2).mul h₂)

theorem gap (hy : y≠1) (h : value y*b= -1) :
    (value y+b)*(1-y^2)=4*y := by
  have h₁ := sub_ne_zero.mpr hy.symm
  unfold value at h ⊢
  field_simp at h ⊢
  linear_combination (1-y)^2*h

theorem exclude_double (hh : 0<h) (hy : y∈roots h) (hv : v∈roots h)
    (hy' : y≠1) (hv' : v≠1) (hw' : w≠1)
    (ht : value y*b= -1) (hc : value v*value w= -1)
    (hg : value y+b=2*(value v+value w)) (hn : value v≠value w) : False := by
  have hy0 := unit_ne (roots_unit hh hy)
  have hv0 := unit_ne (roots_unit hh hv)
  have he : 2*v*(1-y^2)=y*(1-v^2) := by
    linear_combination (1-v^2)/4*gap hy' ht - (1-y^2)/2*gap hv' hc -
      (1-y^2)*(1-v^2)/4*hg
  have hi (x) (hx : x∈roots h) := integral_root hh ((mem_roots hh).mp hx)
  have hu : IsIntegral ℤ (v*(1-y^2)*y⁻¹) :=
    ((hi v hv).mul (isIntegral_one.sub ((hi y hy).pow 2))).mul (hi _ (inv_mem_roots hh hy))
  have he' : 1-v^2=2*(v*(1-y^2)*y⁻¹) := by
    field_simp
    linear_combination -he
  have h₁ := integral_half hh (show v^2∈roots h by rw [sq];exact mul_mem_roots hh hv hv) hu he'
  have h₂ : v^2= -1 := by
    apply (sq_eq_one_iff.mp h₁).resolve_left
    intro h
    rcases sq_eq_one_iff.mp h with h|h
    · exact hv' h
    rw [h] at hc
    norm_num [value] at hc
  have h₃ : v=w := by
    apply mul_left_cancel₀ hv0
    rw [←sq,h₂,mult_neg hv' hw' hc]
  exact hn (congrArg value h₃)

end EvenStep

end Cotangent

