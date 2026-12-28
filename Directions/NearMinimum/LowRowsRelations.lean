module

public import Directions.NearMinimum.LowRowsCompare

/-!
# Two quartic comparisons for any power of the starts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Floor

open scoped Classical Pointwise ComplexConjugate
open Views Views.Spread Observers LinearBound Corners Board
variable {P : Finset ℂ} {J : Finset ℕ} {T : ℕ → Tri} {n m k t d j l r s : ℕ}
    {X Y A V W R U B Q : Finset ℂˣ} {x y z a b c u v w : ℂˣ}

variable {L S U₀ : Finset ℂ} {p q f g e y₁ z₁ w₁ x₁ t₁ H μ : ℂ}

theorem norm_equation {w x t z : ℂ} (hz : ‖z‖=1) (hy : ‖par w x t z‖=1) :
    quadAt (t*conj w) (-(t*conj x+x*conj w)) (t*conj t+x*conj x+w*conj w-1)
      (-(x*conj t+w*conj x)) (w*conj t) z := by
  have h₁ : z^2*conj (par w x t z) = conj t-z*conj x+z^2*conj w := by
    simp only [par,map_add,map_sub,map_mul,map_pow]
    linear_combination ((z*conj z+1)*conj t-z*conj x)*unit_conj hz
  have h₂ := unit_conj hy
  unfold quadAt
  have he := congrArg (fun u => par w x t z*u) h₁
  change par w x t z*(z^2*conj (par w x t z)) = par w x t z*(conj t-z*conj x+z^2*conj w) at he
  rw [←mul_assoc,mul_comm (par w x t z),mul_assoc,h₂,mul_one,par] at he
  linear_combination -he

structure Relations (p H t x w u : ℂ) : Prop where
  top : x*t=u*conj t*p
  low : x*w=u*conj t*(H*conj p)
  side : t*conj x+x*conj w=t*conj w*p
  corner : w*conj t=t*conj w*H
  unit : u*conj u=1
  alive : H≠0

namespace SingleGap
variable (h : SingleGap X A V W)
include h

theorem raised_unit (p) (hm : p∈raised A j) : ‖p‖=1 := by
  obtain ⟨a,ha,rfl⟩ := mem_raised.mp hm
  exact unit_power (h.unit_start ha) _

theorem relations (hs : (raised A j).card=4) : Relations (total (raised A j))
    (detSet (raised A j)) (powerSum V j) (powerSum X j) (powerSum W j) (mass V^j) := by
  obtain ⟨hb,hd,-⟩ := compare_four hs h.raised_unit (h.square j)
  have he (p) (hm : p∈raised A j) :
      ‖par (powerSum W j) (powerSum X j) (powerSum V j) p‖=1 := by
    obtain ⟨a,ha,rfl⟩ := mem_raised.mp hm
    rw [←h.equation ha]
    exact unit_power (h.val_norm ha) _
  obtain ⟨hf,-,hg⟩ := compare_four hs h.raised_unit
    (fun z hz => norm_equation (h.raised_unit _ hz) (he z hz))
  exact ⟨neg_inj.mp hb,neg_inj.mp hd,neg_inj.mp hf,hg,unit_conj (h.vertex_prod _),
    prod_ne_zero_iff.mpr fun _ hm => unit_ne (h.raised_unit _ hm)⟩

end SingleGap

end CompleteViews.Floor

end Directions
