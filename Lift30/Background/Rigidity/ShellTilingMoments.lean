module

public import Lift30.Background.Rigidity.ShellTilingParameters

/-!
# Multiplicity of a two-step translation on the shell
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
open Pressure Pressure.Cover Energy Incidence CompleteViews.Rates
variable (s : ShellSet V)
include s

theorem ShellSet.row (g : G → ℤ) :
    (∑ x∈V, ∑ y∈V, g (x*y))=2*(∑ z∈restricted V, g z)+
      (∑ x∈V, g (x*x))+((V.card:ℤ)-2)*g 1 := by
  have hv (p : G × G) (hp : p∈V ×ˢ V) : p.1*p.2∈V*V :=
    mul_mem_mul (mem_product.mp hp).1 (mem_product.mp hp).2
  have ht (x) (hx : x∈V) : x*x∈V*V := mul_mem_mul hx hx
  have hh := sum_fiberwise_of_maps_to' (g:=fun p : G×G => p.1*p.2) hv g
  have hs := sum_fiberwise_of_maps_to' (g:=fun x => x*x) ht g
  simp only [sum_const,nsmul_eq_mul,ordered_pairs,sum_product] at hh
  simp only [sum_const,nsmul_eq_mul] at hs
  change (∑ x∈V*V, (Pressure.diag V x:ℤ)*g x)=_ at hs
  have he (z) (_hz : z∈V*V) : (Energy.s V z:ℤ)*g z=
      2*(if z∈restricted V then g z else 0)+(Pressure.diag V z:ℤ)*g z+
      (if z=1 then ((V.card:ℤ)-2)*g 1 else 0) := by
    rw [density]
    by_cases hn : z=1
    · rw [hn,ite_eq_left s.base,ite_eq_left s.base,ite_eq_left rfl]
      have hc : (excess V 1:ℤ)=(V.card:ℤ)-2 := by have := s.central;omega
      push_cast
      rw [hc]
      ring
    rw [s.simple hn,ite_eq_right hn]
    split <;> push_cast <;> ring
  rw [←hh,sum_congr rfl he,sum_add_distrib,sum_add_distrib,hs,←mul_sum,sum_ite_mem,
    inter_eq_right.mpr (restricted_subset V),sum_ite_eq',ite_eq_left (restricted_subset _ s.base)]

theorem square (hk : scan (restricted V) k f=fun _ => 1) :
    scan V k (scan V k f)=fun x => 2+scan V (2*k) f x+((V.card:ℤ)-2)*f x := by
  funext x
  have ht := s.row (fun t => f (x/t^k))
  have h₁ := congrFun hk x
  rw [scan_apply] at h₁
  rw [h₁,one_pow,div_one,mul_one] at ht
  simp only [scan_apply,pow_mul,sq,mul_pow,div_mul_eq_div_div] at ht ⊢
  exact ht

omit s [DecidableEq G] in
theorem combine (V : Finset G) (k : ℕ) (b c : ℤ) (f g : FieldFn G) (x : G) :
    scan V k (fun z => b+g z+c*f z) x=(V.card:ℤ)*b+scan V k g x+c*scan V k f x := by
  simp only [scan_apply,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]

variable (h : Perfect (restricted V) f)
include h

theorem fourth (x : G) :
    ((scan V 1)^4) f x=
      2*(V.card:ℤ)^2+4*V.card-2+scan V 4 f x+
        2*((V.card:ℤ)-2)*scan V 2 f x+((V.card:ℤ)-2)*((V.card:ℤ)-1)*f x := by
  have hh := square s h.eqn
  have ht := square s (h.dilate (by decide) s.two)
  change scan V 1 (scan V 1 (scan V 1 (scan V 1 f))) x=_
  rw [hh,show 2*1=2 by decide]
  have he : scan V 1 (fun x => 2+scan V 2 f x+((V.card:ℤ)-2)*f x)=
      fun x => (V.card:ℤ)*2+scan V 1 (scan V 2 f) x+((V.card:ℤ)-2)*scan V 1 f x :=
    funext (combine V 1 _ _ f _)
  rw [he,combine,exchange V V 1 2,exchange V V 1 2,hh,combine,show 2*1=2 by decide,ht]
  norm_num
  ring

end Shell.Flow

end Directions
