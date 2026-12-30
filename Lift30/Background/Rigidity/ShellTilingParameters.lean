module

public import Lift30.Background.Rigidity.ShellTilingThree

/-!
# Size and coprimality conditions for the shell
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B T V : Finset G}
  {x y z a b c : G} {n k l p i j N r : ℕ}
variable {f g : FieldFn G}
open Pressure Pressure.Cover
variable (s : ShellSet V)
include s

theorem ShellSet.base : (1:G)∈restricted V := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0<V.card by have := s.large;omega)
  have ht := mul_mem_restricted ha (s.inv ha) (s.distinct ha)
  rwa [mul_inv_cancel] at ht

theorem ShellSet.central : excess V 1+2=V.card := by
  have he : endpoints V 1=V := by
    apply Subset.antisymm (filter_subset ..)
    intro a ha
    have ht := endpoint ha (s.inv ha) (s.distinct ha)
    rwa [mul_inv_cancel] at ht
  rw [excess,he]
  have := s.large
  omega

theorem ShellSet.length : V.card=2*lost V+2 := by
  have hv := excess_sum V
  rw [sum_eq_single_of_mem _ (restricted_subset _ s.base) (fun _ _ hh => s.simple hh)] at hv
  rw [←hv,s.central]

theorem ShellSet.minimum : 3≤lost V := by
  have := s.large
  rw [s.length] at this
  omega

theorem ShellSet.area : (restricted V).card=2*lost V^2+2*lost V+1 := by
  have h := Pressure.Cover.budget V
  rw [s.length] at h
  nlinarith

theorem ShellSet.sparse : 2*V.card+1<(restricted V).card := by
  rw [s.area,s.length]
  nlinarith [s.minimum]

theorem ShellSet.odd : Odd (restricted V).card := by
  rw [s.area]
  exact (size23 _).1

theorem ShellSet.two : Nat.Coprime 2 (restricted V).card :=
  Nat.coprime_two_left.mpr s.odd

theorem ShellSet.four : Nat.Coprime 4 (restricted V).card := s.two.pow_left 2

theorem ShellSet.three : Nat.Coprime 3 (restricted V).card := by
  rw [s.area,Nat.prime_three.coprime_iff_not_dvd]
  exact (size23 _).2

end Shell.Flow

end Directions
