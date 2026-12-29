module

public import Directions.Arithmetic.CoronaTwo

/-!
# All vacancies lie in a single coset, except for the full period of size two
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


structure Shell (A H X : Finset ℂˣ) : Prop extends Completion A H X, EdgeCase A

theorem EdgeCase.shell (e : EdgeCase A) :
    Shell A (A*A).mulStabilizer (A*(A*A).mulStabilizer) := by
  obtain ⟨z,hz⟩ := e.misses
  obtain ⟨x,hx,-⟩ := exists_square_of_missing hz
  exact ⟨⟨⟨x,hx⟩,rfl,rfl,by have := e.size_full;omega⟩,e⟩

namespace Shell
variable (s : Shell A H X)
include s

theorem gap_exact : H.card = 2*(X.card-A.card)+2 := by
  have := s.gap
  have := s.size_full
  omega

theorem even : Even H.card := ⟨X.card-A.card+1, by have := s.gap_exact;omega⟩

theorem factor : (A*A).card = (2*(phases H.card A).card-1)*H.card := by
  rw [Nat.sub_mul,one_mul,mul_assoc,←s.toCompletion.size]
  have := s.balance
  omega

theorem narrow (hx : x∈A) (hm : x*x∈missing A) :
    2*(fibre A H x).card = H.card+2 := by
  have hl := fibre_min s.group hx
  rw [←s.fill] at hl
  have := s.balance
  have := s.size_full
  by_contra hn
  exact (mem_sdiff.mp hm).2 (Phase.filled (u:=x) (v:=x) s.group (by omega)
    (self_mem_translate s.group.one_mem))

theorem union (hx : x∈A) (hm : x*x∈missing A) :
    A ∪ translate x H = X := by
  have ht := card_inter_add_card_union A (translate x H)
  rw [card_translate] at ht
  refine eq_of_subset_of_card_le (union_subset s.contain (s.orbit (s.contain hx))) ?_
  have hv := s.narrow hx hm
  unfold fibre at hv
  have := s.balance
  have := s.size_full
  omega

theorem common (hh : 2<H.card) (hx : x∈A) (hm : x*x∈missing A)
    (hy : y∈A) (hn : y*y∈missing A) : y∈translate x H := by
  have hg := s.gap_exact
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<(X\A).card by
    rw [card_sdiff_of_subset s.contain];omega)
  obtain ⟨hz,hnz⟩ := mem_sdiff.mp hz
  have hv := (mem_union.mp ((s.union hx hm).symm.subset hz)).resolve_left hnz
  have hw := (mem_union.mp ((s.union hy hn).symm.subset hz)).resolve_left hnz
  rw [←power_eq s.group,←(power_eq s.group).mpr hv,←(power_eq s.group).mpr hw]

end Shell

end Turn.Critical

end Directions
