module

public import Lift30.Background.Groups.BoundedCoverNormalize

/-!
# The equality set is closed under cubing and has controlled quotients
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
variable (bnd : Centered A k)
include bnd

theorem Centered.reflect (hx : x∈A) : x∈paired A 1 :=
  paired_mem.mpr ⟨hx,by rw [one_div];exact bnd.inv hx⟩

theorem Centered.forced (hx : x∈A) (hn : x*x≠1) (hy : y∈A) (hz : z∈A)
    (hne : y≠z) (he : y*z=x*x) : y=x⁻¹ ∨ z=x⁻¹ := by
  simpa only [one_div] using bnd.focus.partner (mate_mem.mpr ⟨bnd.reflect hx,hn⟩)
    (bnd.reflect hy) hz hne he

theorem Centered.cube (hx : x∈A) : x^3∈A := by
  by_cases hn : x*x=1
  · rwa [pow_succ,sq,hn,one_mul]
  obtain ⟨y,hy,z,hz,hne,he⟩ := mem_restricted.mp (bnd.group.mul_mem (bnd.sub hx) (bnd.sub hx))
  rcases bnd.forced hx hn hy hz hne he with rfl|rfl
  · rw [inv_mul_eq_iff_eq_mul] at he
    rwa [pow_succ',sq,←he]
  rw [mul_inv_eq_iff_eq_mul] at he
  rwa [pow_succ,sq,←he]

theorem Centered.r_eq_s (z : G) : r A z=s A z := by
  rw [r,←filter_mem_eq_inter,s]
  congr 1
  refine filter_congr fun x hx => ?_
  rw [mem_translate_inv,mem_translate_inv]
  constructor
  · intro h
    simpa [mul_comm] using bnd.inv h
  intro h
  simpa [mul_comm] using bnd.inv h

theorem Centered.off (hz : z∈restricted A) (hn : z≠1) :
    s A z=diag A z+2 := by
  have hh : excess A z=0 := Nat.eq_zero_of_not_pos (fun h => hn (bnd.focus.only h))
  rw [density,ite_eq_left hz,hh,add_zero]

theorem Centered.off_le (hn : z≠1) : diag A z≤1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  obtain ⟨hy,hv⟩ := mem_filter.mp hy
  exact bnd.focus.square hx hy (he ▸ hn) (he.trans hv.symm)

theorem Centered.max_three (hn : z≠1) : r A z≤3 := by
  rw [bnd.r_eq_s,density,show excess A z=0 from
    Nat.eq_zero_of_not_pos (fun h => hn (bnd.focus.only h))]
  have := bnd.off_le hn
  split <;> omega

end Pressure.Cover

end Directions
