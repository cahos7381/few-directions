module

public import Addenda.Configurations.PairMinimumBounds

/-!
# The exceptional strip and its first witnessing order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Minimum

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc
open Turn.Span

def beyond (n m : ℕ) :=
  n≤m ∧ m+7≤3*n ∧ (2*n≤m+3 ∨ 2*n=m+4 ∧ Even n)

def nextOrder (n m : ℕ) := if Even n ∧ Even m then m+2 else m+1

theorem pair_index (hP : Regular P) (hn : 5≤P.card) (hv : vacancies P i=2) :
    i+1<(lines P).card := by
  unfold vacancies at hv
  obtain ⟨a,x,y,h,-⟩ := exists_at (P:=P) (i:=i+1) (by omega)
  rw [←slope_count hP]
  exact h.bound

theorem obstruction (hn : 5≤P.card) (he : OnEllipse P) (hx : Set.InjOn re ↑P)
    (hv : vacancies P i=2) (hf : ¬FitsOrder P (lines P).card) :
    beyond P.card (lines P).card := by
  have hP : Regular P := ⟨he.general,hx⟩
  refine ⟨n_lower hP (by omega),rail_limit hP he hn hv,?_⟩
  by_cases hl : 2*P.card≤(lines P).card+3
  · exact .inl hl
  have h := (jamison_threshold_obstructions hn (m:=(lines P).card) (j:=2) (by omega)).mp
    ⟨P,i,rfl,he,hx,rfl,pair_index hP hn hv,hv,hf⟩
  rcases h with ⟨-,-,h|⟨hm,hh⟩⟩|⟨h,-⟩
  · omega
  · exact .inr ⟨hm.symm,hh⟩
  omega

theorem next_bounds (n m : ℕ) : m<nextOrder n m ∧ nextOrder n m≤m+2 := by
  unfold nextOrder;split_ifs <;> omega

theorem next_build (hn : 5≤n) (h : beyond n m) :
    Realized n m 2 (nextOrder n m) := by
  obtain ⟨hm,hu,hl⟩ := h
  rcases Nat.even_or_odd n with he|he
  · apply (jamison_even_pair_first hn he).mpr
    refine ⟨hm,(next_bounds ..).1.le,hu,.inr (by omega),?_⟩
    intro ht
    rw [nextOrder,ite_eq_left ⟨he,ht⟩,Nat.even_iff]
    rw [Nat.even_iff] at ht;omega
  have ha := Nat.not_even_iff_odd.mpr he
  rw [nextOrder,ite_eq_right (fun h => ha h.1)]
  have hv := hl.resolve_right (fun h => ha h.2)
  rcases Nat.even_or_odd m with ht|ht
  · exact (jamison_odd_host_first hn he (Nat.odd_iff.mpr (by rw [Nat.even_iff] at ht;omega))).mpr
      ⟨hm,by omega,hu,.inr hv⟩
  exact (jamison_two_holes_odd hn hv ht).mpr ⟨by omega,hu⟩

theorem next_min (hn : 5≤n) (h : beyond n m) :
    IsLeast {N | m<N ∧ Realized n m 2 N} (nextOrder n m) := by
  refine ⟨⟨(next_bounds ..).1,next_build hn h⟩,?_⟩
  rintro N ⟨hl,hN⟩
  unfold nextOrder
  split_ifs with ht
  · have hv := ((jamison_even_pair_first hn ht.1).mp hN).2.2.2.2 ht.2
    have := Nat.even_iff.mp ht.2
    rw [Nat.even_iff] at hv
    omega
  omega

end Turn.Minimum

end Directions
