module

public import Lift30.Background.Supports.StretchPairs

/-!
# Concentration and saturation below the improved order bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Energy Incidence
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q u' v' : G}
def Near (A : Finset G) (k N : ℕ) :=
  N+k+3*A.card+2*lost A*(lost A+k+1) < A.card^2+2+2*lost A

structure Focus (A : Finset G) (k : ℕ) (c : G) : Prop where
  quota : (torsion A).card≤k
  loss : 0<lost A
  central : excess A c=2*lost A
  full : diag A c=k

theorem Near.large (h : Near A k N) (ha : A.Nonempty)
    (hk : (torsion A).card≤k) (hn : (A/A).card≤N) :
    ∃ z∈A*A, 0<excess A z ∧ 2*lost A+2*k≤excess A z+2*diag A z := by
  by_contra! hh
  have hB (z) (hz : z∈A*A) :
      (s A z)^2+2*diag A z ≤ (diag A z)^2+2*s A z+
        (2*lost A+2*k)*excess A z+4*(if z∈restricted A then diag A z else 0) := by
    have hp := price (A:=A) (z:=z) (le_refl (diag A z))
    by_cases he : excess A z=0
    · simpa only [he,mul_zero,zero_pow (by decide : 2≠0),add_zero] using hp
    specialize hh z hz (Nat.pos_of_ne_zero he)
    obtain ⟨i,hi⟩ := even_excess A z
    have hv : 2*(1+diag A z)+excess A z≤2*lost A+2*k := by omega
    have hu := Nat.mul_le_mul_right (excess A z) hv
    rw [add_mul] at hu
    nlinarith
  have ho := sum_le_sum (s:=A*A) (fun z hz => hB z hz)
  simp only [sum_add_distrib,←mul_sum,diag_sum,sum_s,excess_sum,
    sum_ite_mem,inter_eq_right.mpr (restricted_subset A)] at ho
  rw [←energy_eq] at ho
  have hl := lower ha
  have hm := marked_le A
  unfold Near at h
  unfold marked at hm
  nlinarith

theorem Near.focus (h : Near A k N) (ha : A.Nonempty)
    (hk : (torsion A).card≤k) (hn : (A/A).card≤N) :
    ∃ c, Focus A k c := by
  obtain ⟨c,-,he,hb⟩ := h.large ha hk hn
  have := excess_le A c
  have := (diag_le A c).trans hk
  exact ⟨c,hk,by omega,by omega,by omega⟩

end Pressure

end Directions
