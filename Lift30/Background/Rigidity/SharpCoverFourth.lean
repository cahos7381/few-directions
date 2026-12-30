module

public import Lift30.Background.Rigidity.SharpCoverRows

/-!
# Three divides the fourth mixed multiplicity away from the vertices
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
def fourth (A : Finset G) (z : G) := (A.filter fun x => z/(x*x*(x*x))∈A).card

theorem fourth_as (A : Finset G) (z : G) :
    fourth A z=(A.filter fun x => z∈translate (x*x*(x*x)) A).card := by
  unfold fourth
  simp only [mem_translate_inv,div_eq_mul_inv,mul_comm z]

variable (f : Hollow A)
include f

theorem Hollow.four_total : (∑ z∈restricted A, fourth A z)=A.card^2 := by
  have h (x) (hx : x∈A) : translate (x*x*(x*x)) A⊆restricted A := by
    have ht := f.group.mul_mem (f.sub hx) (f.sub hx)
    exact image_subset_iff.mpr (fun _ hy => f.group.mul_mem (f.group.mul_mem ht ht) (f.sub hy))
  simp_rw [fourth_as]
  rw [←count_both _ _ _ h]
  simp [sq]

theorem Hollow.mixed_row (hi : SqInj A) (hz : z∈restricted A) :
    (∑ x∈A, mixed A (z/(x*x)))=2*A.card+fourth A z+(if z∈A then 2*lost A else 0) := by
  let g := fun t => if z/(t*t)∈A then 1 else (0:ℕ)
  have hv (x : G) : mixed A (z/(x*x))=∑ y∈A, g (x*y) := by
    unfold mixed
    rw [card_filter]
    refine sum_congr rfl fun y _ => ?_
    unfold g
    rw [mul_mul_mul_comm x y,←div_mul_eq_div_div]
  rw [sum_congr rfl (fun x _ => hv x),f.pair_row g]
  have hh : (∑ x∈A, g (x*x))=fourth A z := by rw [fourth,card_filter]
  rw [hh,show (∑ t∈restricted A, g t)=A.card from f.sq_sweep hi hz]
  simp [g,mul_ite]

theorem Hollow.four_mod (hi : SqInj A) (hc : CubeInj A) (hn : A.card%3=0)
    (hz : z∈restricted A) : fourth A z%3=(if z∈A then 2 else 0) := by
  have h : 3∣∑ x∈A, mixed A (z/(x*x)) := by
    apply Finset.dvd_sum
    intro x hx
    exact Nat.dvd_of_mod_eq_zero (f.zero_mod hc hn
      (f.group.div_mem hz (f.group.mul_mem (f.sub hx) (f.sub hx))))
  rw [f.mixed_row hi hz] at h
  have := f.size
  split_ifs at h ⊢ <;> omega

theorem Hollow.four_vertex (hi : SqInj A) (hc : CubeInj A) (hn : A.card%3=0)
    (hz : z∈A) : fourth A z=2 := by
  have he := f.zero_center hi hc hn
  rw [f.central,card_eq_zero] at he
  have hk (x) (hx : x∈A) : (A∩translate (x*x*(x*x)) A).card=2 := by
    have ht := f.group.mul_mem (f.sub hx) (f.sub hx)
    have hp : x*x∉A := fun h => notMem_empty x (he ▸ mem_filter.mpr ⟨hx,h⟩)
    have hv : x*x*(x*x)≠1 := fun h =>
      f.nonfixed hx (hi ht f.group.one_mem (h.trans (one_mul _).symm))
    change r A (x*x*(x*x))=2
    rw [f.r_eq_s,f.off (f.group.mul_mem ht ht) hv,f.diagonal hi ht,ite_eq_right hp]
  let T := fun x => A∩translate (x*x*(x*x)) A
  have ht := count_both A A T (fun _ _ => inter_subset_left)
  rw [sum_congr rfl (show ∀ x∈A, (T x).card=2 from hk)] at ht
  have hs : (∑ x∈A, (2:ℕ))=∑ x∈A, fourth A x := by
    rw [ht]
    refine sum_congr rfl fun x hx => ?_
    simp only [fourth_as,T,mem_inter,hx,true_and]
  have hl (x) (hx : x∈A) : 2≤fourth A x := by
    have hv := f.four_mod hi hc hn (f.sub hx)
    rw [ite_eq_left hx] at hv
    omega
  exact ((sum_eq_sum_iff_of_le hl).mp hs z hz).symm

end Pressure.Cover

end Directions
