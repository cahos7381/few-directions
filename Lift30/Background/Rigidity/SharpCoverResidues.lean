module

public import Lift30.Background.Rigidity.SharpCoverMoment

/-!
# Mixed multiplicities in residue classes zero and one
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
variable (f : Hollow A) (hi : SqInj A) (hc : CubeInj A)
include f hi hc

theorem Hollow.no_one (hn : A.card%3=1) : False := by
  have hv (z) (hz : z∈restricted A) : 5*mixed A z ≤
      (mixed A z)^2+4+(if z∈A then 2 else 0) := by
    have h := f.mod hc hz
    split
    · rename_i ha
      rw [f.vertex hi hc ha]
      decide
    rename_i ha
    rw [ite_eq_right ha,hn] at h
    rcases show mixed A z=1 ∨ 4≤mixed A z by omega with h|h
    · rw [h];decide
    nlinarith
  have h := sum_le_sum (s:=restricted A) (fun z hz => hv z hz)
  rw [←mul_sum,f.total,sum_add_distrib,sum_add_distrib,sum_ite_mem,
    inter_eq_right.mpr f.sub,sum_const,sum_const,smul_eq_mul,smul_eq_mul,f.moment hi] at h
  have := budget A
  have := mixed_le A 1
  have := f.size
  have := f.depth
  omega

omit hi in
theorem Hollow.zero_mod (hn : A.card%3=0) (hz : z∈restricted A) :
    mixed A z%3=0 := by rw [f.mod hc hz,hn];simp

theorem Hollow.zero_center (hn : A.card%3=0) : mixed A 1=0 := by
  let B := (restricted A).erase 1
  have h0 := f.group.one_mem
  have hl : 3*(∑ z∈B, mixed A z)≤∑ z∈B, mixed A z^2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro z hz
    have := f.zero_mod hc hn (mem_erase.mp hz).2
    rcases show mixed A z=0 ∨ 3≤mixed A z by omega with he|he
    · rw [he];decide
    nlinarith
  have hv := f.moment hi
  have ht := f.total
  rw [←sum_erase_add _ _ h0] at hv ht
  unfold B at hl
  have he : mixed A 1≤4 := by nlinarith
  have hw : (∑ z∈restricted A, (mixed A z)^2) ≡ ∑ z∈restricted A, mixed A z [MOD 2] := by
    generalize restricted A=U
    induction U using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert x U hx ih =>
      rw [sum_insert hx,sum_insert hx]
      refine Nat.ModEq.add ?_ ih
      rw [sq,Nat.ModEq,Nat.mul_mod]
      have h : mixed A x%2=0 ∨ mixed A x%2=1 := by omega
      rcases h with ha|ha <;> rw [ha]
  rw [f.moment hi,f.total] at hw
  have := f.zero_mod hc hn h0
  unfold Nat.ModEq at hw
  omega

theorem Hollow.binary (hn : A.card%3=0) (hz : z∈restricted A) :
    mixed A z=0 ∨ mixed A z=3 := by
  have hw (x) (hx : x∈restricted A) : 3*mixed A x≤(mixed A x)^2 := by
    have := f.zero_mod hc hn hx
    rcases show mixed A x=0 ∨ 3≤mixed A x by omega with he|he
    · rw [he];decide
    nlinarith
  have hh : (∑ z∈restricted A, 3*mixed A z)=∑ z∈restricted A, (mixed A z)^2 := by
    rw [←mul_sum,f.total,f.moment hi,f.zero_center hi hc hn,add_zero]
  have hm := (sum_eq_sum_iff_of_le hw).mp hh z hz
  have := f.zero_mod hc hn hz
  by_contra! ha
  have : 4≤mixed A z := by omega
  nlinarith

end Pressure.Cover

end Directions
