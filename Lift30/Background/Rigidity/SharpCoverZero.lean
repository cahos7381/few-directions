module

public import Lift30.Background.Rigidity.SharpCoverFiveMod

/-!
# A contradiction for cardinalities divisible by three
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
variable (f : Hollow A) (hi : SqInj A) (hc : CubeInj A) (hn : A.card%3=0)
include f hi hc hn

theorem Hollow.residue5 : A.card%5=1 ∨ A.card%5=2 := by
  have hh : ∃ z∈A, fifths A z≤1 := by
    by_contra! hm
    have hs := sum_le_sum (s:=A) (f:=fun _ => 2) (g:=fifths A)
      (fun z hz => show 2≤fifths A z from hm z hz)
    have hu := hs.trans (sum_le_sum_of_subset_of_nonneg f.sub (fun _ _ _ => Nat.zero_le _))
    rw [sum_const,smul_eq_mul,f.fifths_sum] at hu
    have := f.large
    omega
  obtain ⟨z,hz,hv⟩ := hh
  have h := quint_mod A z
  rw [f.five_row hi (f.sub hz),f.vertex hi hc hz,f.four_vertex hi hc hn hz,ite_eq_left hz] at h
  exact five_inside f.size hv h

theorem Hollow.cost5 (hz : z∈restricted A) :
    3≤fourth A z+fifths A z+(if z∈A then 1 else 0) := by
  by_cases ha : z∈A
  · rw [ite_eq_left ha,f.four_vertex hi hc hn ha];omega
  have hv := f.four_mod hi hc hn hz
  rw [ite_eq_right ha] at hv ⊢
  by_cases he : fourth A z=0
  · have h := quint_mod A z
    rw [f.five_row hi hz,he,ite_eq_right ha,add_zero,add_zero] at h
    have := five_outside f.size (f.residue5 hi hc hn) (f.binary hi hc hn hz) h
    omega
  omega

theorem Hollow.no_zero : False := by
  have h := sum_le_sum (s:=restricted A) (fun _ hz => f.cost5 hi hc hn hz)
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,f.four_total,f.fifths_sum,
    sum_ite_mem,inter_eq_right.mpr f.sub,sum_const,smul_eq_mul] at h
  have := f.depth
  have := f.size
  have hh : 12≤A.card := by omega
  have := budget A
  nlinarith

end Pressure.Cover

end Directions
