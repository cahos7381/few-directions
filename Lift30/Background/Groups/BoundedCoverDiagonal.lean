module

public import Lift30.Background.Groups.BoundedCoverSparse

/-!
# At least one repeated direction must be a tangent at even critical order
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
theorem Critical.reflection (bnd : Critical A 2) (hd : 2≤lost A) :
    ∃ c∈A*A, 0<excess A c ∧ 0<diag A c := by
  by_contra! hh
  have hp (z) (hz : z∈A*A) : (s A z)^2+2*diag A z ≤ (diag A z)^2+2*s A z+
      2*excess A z+(excess A z)^2+4*(if z∈restricted A then diag A z else 0) := by
    by_cases he : 0<excess A z
    · simpa using price (hh z hz he)
    have h := price (A:=A) (z:=z) (le_refl (diag A z))
    rw [show excess A z=0 by omega] at h ⊢
    simpa using h
  have hu := sum_le_sum (s:=A*A) (fun z hz => hp z hz)
  simp only [sum_add_distrib,←mul_sum,diag_sum,sum_s,excess_sum,
    sum_ite_mem,inter_eq_right.mpr (restricted_subset A)] at hu
  rw [←energy_eq] at hu
  have hl := lower bnd.toFull.ne
  have hv := spread_total A
  have hw := marked_le A
  unfold spread at hv
  unfold marked at hw
  have ht := bnd.margin
  have hk := bnd.quota
  have hn := bnd.toFull.quot
  nlinarith

structure Axis (A : Finset G) (c : G) : Prop where
  loss : 0<lost A
  central : excess A c=2*lost A

variable (f : Axis A c)
include f

theorem Axis.live : c∈restricted A := by
  by_contra h
  have hh := f.central
  rw [excess,empty h,card_empty] at hh
  have := f.loss
  omega

theorem Axis.only (he : 0<excess A z) : z=c := by
  by_contra hn
  have hz : z∈restricted A := by
    by_contra h
    rw [excess,empty h,card_empty] at he
    omega
  have h : ({z,c} : Finset G)⊆A*A := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨restricted_subset _ hz,restricted_subset _ f.live⟩
  have hs := sum_le_sum_of_subset_of_nonneg (f:=excess A) h (fun _ _ _ => Nat.zero_le _)
  rw [excess_sum,sum_insert (by simpa using hn : z∉({c} : Finset G)),sum_singleton,f.central] at hs
  omega

theorem Axis.cross (hx : x∈A) (hy : y∈A) (hp : p∈A) (hq : q∈A)
    (hxy : x≠y) (hpq : p≠q) (hpx : p≠x) (hpy : p≠y) (he : x*y=p*q) :
    x*y=c := by
  have ht : p∈endpoints A (x*y) := by rw [he];exact endpoint hp hq hpq
  have hu : y∈endpoints A (x*y) := by rw [mul_comm];exact endpoint hy hx hxy.symm
  exact f.only (Nat.sub_pos_of_lt (two_lt_card.mpr
    ⟨p,ht,x,endpoint hx hy hxy,y,hu,hpx,hpy,hxy⟩))

theorem Axis.size : (endpoints A c).card=2*lost A+2 := by
  have h := f.central
  have := f.loss
  unfold excess at h
  omega

theorem Axis.leftover (bnd : Critical A k) (hd : 2≤lost A) :
    (single A c).card≤1 := by
  have hs := single_card A c
  rw [paired_card,f.size,bnd.size] at hs
  rcases bnd.parity with rfl|rfl
  · omega
  obtain ⟨z,-,hz,h⟩ := bnd.reflection hd
  rw [f.only hz] at h
  omega

end Pressure.Cover

end Directions
