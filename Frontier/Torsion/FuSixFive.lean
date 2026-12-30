/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixTraceBasis

/-!
# Contradiction for the fifth-root component of the phase
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Fu
namespace Six
open _root_.Directions.Torsion IntermediateField
open scoped ComplexConjugate

variable {n : ℕ} {r U V : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

theorem conj_power {k i j : ℕ} (hr : IsPrimitiveRoot r k) (hk : 0<k) (he : i+j=k) :
    conj (r^i)=r^j := by
  have hu : ‖r^i‖=1 := by rw [norm_pow,root_unit hk hr.pow_eq_one,one_pow]
  rw [←Complex.inv_eq_conj hu]
  apply mul_left_cancel₀ (unit_ne hu)
  rw [mul_inv_cancel₀ (unit_ne hu),←pow_add,he,hr.pow_eq_one]

theorem five_eq {t : ℂ} (ht : t^2=1-t) (ht' : conj t=t)
    (he : (U+V*t)*conj (U+V*t)=2-t) :
    (U*conj U+V*conj V-2)+(U*conj V+V*conj U-V*conj V+1)*t=0 := by
  rw [map_add,map_mul,ht'] at he
  linear_combination he - V*conj V*ht

theorem Layer.no_five (d : Layer T X 5 n r) : False := by
  have hr := d.phase
  have ha := geom hr.pow_eq_one (hr.ne_one (by decide))
  norm_num [sum_range_succ] at ha
  let t := r+r^4
  let U := d.sums 0-d.sums 2
  let V := d.sums 1-d.sums 2
  have ht : t^2=1-t := by
    unfold t
    linear_combination ha+(2+r^3)*hr.pow_eq_one
  have hc : conj r=r^4 := by simpa using conj_power (i:=1) (j:=4) hr (by decide) (by decide)
  have ht' : conj t=t := by
    unfold t
    rw [map_add,hc,←hc,starRingEnd_self_apply,add_comm]
  have hs : ∑ i∈T,X i=U+V*t := by
    rw [d.sum_eq]
    norm_num [sum_range_succ,U,V,t]
    rw [←d.mirror 1 4 (by decide) (by decide) (by decide),
      ←d.mirror 2 3 (by decide) (by decide) (by decide)]
    linear_combination d.sums 2*ha
  have he := d.bad.eq
  rw [hs,complementary (root_unit d.bad.pos d.bad.phase),hc,sub_sub] at he
  have h := five_eq ht ht' he
  have hu : U∈cyc n := (cyc n).sub_mem (d.inside d.pos 0) (d.inside d.pos 2)
  have hv : V∈cyc n := (cyc n).sub_mem (d.inside d.pos 1) (d.inside d.pos 2)
  have hu' := conjugate d.pos hu
  have hv' := conjugate d.pos hv
  have h₀ : (2:ℂ)∈cyc n := by simp
  obtain ⟨h₁,h₂⟩ := unique_five d.pos d.co hr
    ((cyc n).sub_mem ((cyc n).add_mem ((cyc n).mul_mem hu hu') ((cyc n).mul_mem hv hv')) h₀)
    ((cyc n).add_mem ((cyc n).sub_mem ((cyc n).add_mem ((cyc n).mul_mem hu hv')
      ((cyc n).mul_mem hv hu')) ((cyc n).mul_mem hv hv')) (cyc n).one_mem) h
  exact no_two d.odd_n d.pos hu hv ((d.integer d.pos 0).sub (d.integer d.pos 2))
    ((d.integer d.pos 1).sub (d.integer d.pos 2)) (sub_eq_zero.mp h₁) (by linear_combination h₂)

end Six
end Fu

end Directions.BandGap.Lift
