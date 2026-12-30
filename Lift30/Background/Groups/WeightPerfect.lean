module

public import Lift30.Background.Groups.WeightProdEq

/-!
# Characterization of the extremal difference and sum distributions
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

structure Perfect (A : Finset G) (k N : ℕ) : Prop where
  all : (A/A).card=N
  involutions : (torsion A).card=k
  tangent : ∀ x∈A, x*x∈restricted A
  small : Small A
  center : ∀ z∈A*A, excess A z=0 ∨ excess A z=2*lost A ∧ diag A z=k

theorem equality (hA : A.Nonempty) (hk : (torsion A).card≤k) (hd : (A/A).card≤N) :
    Sharp A k N ↔ Perfect A k N := by
  rw [sharp_iff hA hk hd,marked_iff,spread_iff,small_iff hA,product_iff hk]
  constructor
  · rintro ⟨hh,hk',ht,hs,hm,hp⟩
    refine ⟨hh,hk',ht,hm,fun z hz => ?_⟩
    by_cases h : excess A z=0
    · exact .inl h
    exact .inr ⟨(hs z hz).resolve_left h,(hp z hz).resolve_left h⟩
  intro f
  exact ⟨f.all,f.involutions,f.tangent,fun z hz => (f.center z hz).imp_right And.left,
    f.small,fun z hz => (f.center z hz).imp_right And.right⟩

theorem Perfect.unique (f : Perfect A k N) (hd : 0<lost A) :
    ∃! z, z∈restricted A ∧ 0<excess A z := by
  have hh : ∃ z∈A*A, 0<excess A z := by
    by_contra! h
    have he := sum_eq_zero (s:=A*A) (f:=excess A) (fun z hz => Nat.eq_zero_of_le_zero (h z hz))
    rw [excess_sum] at he
    omega
  obtain ⟨z,hz,he⟩ := hh
  refine ⟨z,⟨?_,he⟩,?_⟩
  · by_contra ht
    rw [excess,empty ht,card_empty] at he
    omega
  rintro y ⟨hy,hp⟩
  by_contra hn
  have hv := (f.center z hz).resolve_left he.ne'
  have ht : ({y,z} : Finset G)⊆A*A := by
    rw [insert_subset_iff,singleton_subset_iff]
    exact ⟨restricted_subset _ hy,hz⟩
  have hs := sum_le_sum_of_subset_of_nonneg (f:=excess A) ht (fun _ _ _ => Nat.zero_le _)
  rw [excess_sum,sum_insert (by simpa using hn : y∉({z} : Finset G)),sum_singleton] at hs
  omega

end Pressure

end Directions
