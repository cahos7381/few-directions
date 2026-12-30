/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Torsion.FuSixFive

/-!
# Traces and the three equations at seven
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

variable {n : ℕ} {r U V W : ℂ} {ι : Type*} {T : Finset ι} {X : ι → ℂ}

/-- Coefficients of the norm identity in the real trace basis of order seven. -/
structure Seven (U V W : ℂ) : Prop where
  const : U*conj U+V*conj V+(V-W)*conj (V-W)=2
  first : U*conj V+V*conj U-W*conj W= -1
  second : U*conj W+W*conj U+V*conj V-W*conj W-(V*conj W+W*conj V)=0

theorem seven_eq {s t : ℂ} (hs : s^2=2+t) (ht : t^2=1-s-t)
    (hst : s*t= -1-t) (hs' : conj s=s) (ht' : conj t=t)
    (he : (U+V*s+W*t)*conj (U+V*s+W*t)=2-s) :
    (U*conj U+V*conj V+(V-W)*conj (V-W)-2)+
      (U*conj V+V*conj U-W*conj W+1)*s+
      (U*conj W+W*conj U+V*conj V-W*conj W-(V*conj W+W*conj V))*t=0 := by
  rw [map_add,map_add,map_mul,map_mul,hs',ht'] at he
  rw [map_sub]
  linear_combination he - V*conj V*hs - W*conj W*ht - (V*conj W+W*conj V)*hst

theorem seven_terms (hn : 0<n) (hc : Nat.Coprime 7 n) (hr : IsPrimitiveRoot r 7)
    (hu : U∈cyc n) (hv : V∈cyc n) (hw : W∈cyc n)
    (he : (U+V*(r+r^6)+W*(r^2+r^5))*conj (U+V*(r+r^6)+W*(r^2+r^5))=2-(r+r^6)) :
    Seven U V W := by
  have ha := geom hr.pow_eq_one (hr.ne_one (by decide))
  norm_num [sum_range_succ] at ha
  have hs : (r+r^6)^2=2+(r^2+r^5) := by linear_combination (2+r^5)*hr.pow_eq_one
  have ht : (r^2+r^5)^2=1-(r+r^6)-(r^2+r^5) := by
    linear_combination ha+(2+r^3)*hr.pow_eq_one
  have hst : (r+r^6)*(r^2+r^5)= -1-(r^2+r^5) := by
    linear_combination ha+(r+r^4)*hr.pow_eq_one
  have h₁ : conj r=r^6 := by simpa using conj_power (i:=1) (j:=6) hr (by decide) (by decide)
  have h₂ : conj (r^2)=r^5 := conj_power hr (by decide) (by decide)
  have h := seven_eq hs ht hst
    (by rw [map_add,h₁,←h₁,starRingEnd_self_apply,add_comm])
    (by rw [map_add,h₂,←h₂,starRingEnd_self_apply,add_comm]) he
  have u' := conjugate hn hu
  have v' := conjugate hn hv
  have w' := conjugate hn hw
  have wv := (cyc n).sub_mem hv hw
  have h₀ := unique_seven hn hc hr (A:=_) (B:=_) (C:=_) ?_ ?_ ?_ h
  · exact ⟨sub_eq_zero.mp h₀.1,by linear_combination h₀.2.1,h₀.2.2⟩
  · exact (cyc n).sub_mem ((cyc n).add_mem ((cyc n).add_mem ((cyc n).mul_mem hu u')
      ((cyc n).mul_mem hv v')) ((cyc n).mul_mem wv (conjugate hn wv))) (by simp)
  · exact (cyc n).add_mem ((cyc n).sub_mem ((cyc n).add_mem ((cyc n).mul_mem hu v')
      ((cyc n).mul_mem hv u')) ((cyc n).mul_mem hw w')) (cyc n).one_mem
  exact (cyc n).sub_mem ((cyc n).sub_mem ((cyc n).add_mem ((cyc n).add_mem
    ((cyc n).mul_mem hu w') ((cyc n).mul_mem hw u')) ((cyc n).mul_mem hv v'))
    ((cyc n).mul_mem hw w')) ((cyc n).add_mem ((cyc n).mul_mem hv w') ((cyc n).mul_mem hw v'))

theorem Layer.seven (d : Layer T X 7 n r) :
    Seven (d.sums 0-d.sums 3) (d.sums 1-d.sums 3) (d.sums 2-d.sums 3) := by
  have hr := d.phase
  have ha := geom hr.pow_eq_one (hr.ne_one (by decide))
  norm_num [sum_range_succ] at ha
  have hs : ∑ i∈T,X i=(d.sums 0-d.sums 3)+(d.sums 1-d.sums 3)*(r+r^6)+
      (d.sums 2-d.sums 3)*(r^2+r^5) := by
    rw [d.sum_eq]
    norm_num [sum_range_succ]
    rw [←d.mirror 1 6 (by decide) (by decide) (by decide),
      ←d.mirror 2 5 (by decide) (by decide) (by decide),
      ←d.mirror 3 4 (by decide) (by decide) (by decide)]
    linear_combination d.sums 3*ha
  have hc : conj r=r^6 := by simpa using conj_power (i:=1) (j:=6) hr (by decide) (by decide)
  apply seven_terms d.pos d.co hr
    ((cyc n).sub_mem (d.inside d.pos 0) (d.inside d.pos 3))
    ((cyc n).sub_mem (d.inside d.pos 1) (d.inside d.pos 3))
    ((cyc n).sub_mem (d.inside d.pos 2) (d.inside d.pos 3))
  rw [←hs,d.bad.eq,complementary (root_unit d.bad.pos d.bad.phase),hc,sub_sub]

end Six
end Fu

end Directions.BandGap.Lift
