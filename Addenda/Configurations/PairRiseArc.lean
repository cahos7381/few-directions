module

public import Addenda.Configurations.PairRiseHost

/-!
# Consecutive vertices realize every even valid vacancy count at two n minus three directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Rise

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals


theorem neighboring_teeth (hi : 1≤ i) (hl : i+2≤n) :
    teeth n i+teeth n (i+1)=2*(i+1) := by
  unfold teeth Shapes.width
  split_ifs <;> omega

theorem single_cert (hn : 5≤n) (hN : 2*n-2≤N) (hi : 1≤ i) (hl : i+2≤n) :
    Certificate (arc (Margin.base N) n) (2*(n-i-1)) := by
  have hp : 0<N := by omega
  have hg := base_prim hp
  have hz := hg.ne_zero hp.ne'
  have hu := hg.norm'_eq_one hp.ne'
  have hd := large_step hg hN
  apply from_neighbors (N:=N) (s:=Margin.base N^i) (t:=Margin.base N^(i+1))
    (by omega) (on_arc hp hg _)
  · rw [single_labels hu hd (by omega)]
    exact mem_first.mpr ⟨_,hi,by omega,rfl⟩
  · rw [single_labels hu hd (by omega)]
    exact mem_first.mpr ⟨_,by omega,by omega,rfl⟩
  · rw [pow_succ]
  rw [tally_single hn hd hz (by omega),tally_single hn hd hz (by omega),
    neighboring_teeth hi hl,hd.card hz (by omega)]
  omega

theorem single_all (hn : 5≤n) (hN : 2*n-3≤N) (he : Even j) (hj : 2≤j) (hl : j+4≤2*n) :
    Realized n (2*n-3) j N := by
  obtain ⟨l,he⟩ := he
  by_cases ht : N=2*n-3
  · subst N
    rw [show j=2*(l-1+1) by omega]
    exact realized_polygon hn (by omega) (by omega) (by omega)
  have hp : 0<N := by omega
  have hg := base_prim hp
  have hz := hg.ne_zero hp.ne'
  have hu := hg.norm'_eq_one hp.ne'
  have hd := large_step hg (by omega : 2*n-2≤N)
  have hc : (products (arc (Margin.base N) n)).card=2*n-3 := by
    rw [single_labels hu hd (by omega),innerRun]
    exact tile_size hd hz (by simp [hz]) (by omega)
  have hv := single_cert (N:=N) (i:=n-l-1) hn (by omega) (by omega) (by omega)
  rw [show 2*(n-(n-l-1)-1)=j by omega] at hv
  have hk := hd.card hz (by omega : n≤2*n-2)
  have h := normalized (by rw [hk];omega) hp (on_arc hp hg n)
    (mem_arc.mpr ⟨0,by omega,pow_zero _⟩) hg
    (mem_arc.mpr ⟨1,by omega,pow_one _⟩) hc hv
  rwa [hk] at h

theorem row_bound (hP : Regular P) (hi : i<(lines P).card) :
    (Wiring.holes P i).card+2≤P.card := by
  obtain ⟨a,x,y,h,-⟩ := at_exists hP hi
  have hs : ({x,y}:Finset ℂ) ⊆ P.filter (Wiring.active P i) := by
    apply insert_subset
    · exact mem_filter.mpr ⟨h.fst,_,h⟩
    exact singleton_subset_iff.mpr (mem_filter.mpr ⟨h.snd,_,h.flip⟩)
  have hc := card_le_card hs
  rw [card_pair h.ne] at hc
  unfold Wiring.holes
  have ht := P.card_filter_add_card_filter_not (Wiring.active P i)
  omega

theorem valid (hn : 5≤P.card) (hP : Regular P) (hi : i+1<(lines P).card) :
    Even (vacancies P i) ∧ 2≤vacancies P i ∧ vacancies P i+4≤2*P.card := by
  refine ⟨even_vacancies hP i,vacancies_lower hP (by omega) i,?_⟩
  have := row_bound hP hi
  have := row_bound hP (show i<(lines P).card by omega)
  unfold vacancies;omega

end Turn.Rise

end Directions
