module

public import Addenda.Configurations.OddSpanFull

/-!
# The largest direction count at odd cardinality needs exactly one extra vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Span

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc

theorem top_count (hq : 2≤q) (hN : 6*q≤N+3) (hg : IsPrimitiveRoot g N) :
    (bands g (g^(2*q)) (q+1) q).card=6*q-4 := by
  have hp : 0<N := by omega
  have hz := hg.ne_zero hp.ne'
  have hd := large_step hg le_rfl
  have hl : Disjoint (innerRun g 1 (q+1)) (Shapes.tile g (g^(2*q)) (q+1+q-1)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,hh,rfl⟩ := mem_first.mp hx
    obtain ⟨j,hj,he⟩ := mem_tile.mp hy
    rw [←pow_add] at he
    have := positive_inj hd hz (by omega) (by omega) (by omega) (by omega) he
    omega
  have hr : Disjoint (innerRun g 1 (q+1) ∪ Shapes.tile g (g^(2*q)) (q+1+q-1))
      (innerRun g (g^(2*q)) q) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj,hj',rfl⟩ := mem_innerRun.mp hy
    rw [sq,←pow_add,←pow_add] at hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨i,hi,hi',he⟩ := mem_first.mp h
      have := positive_inj hd hz (by omega) (by omega) (by omega) (by omega) he
      omega
    obtain ⟨i,hi,he⟩ := mem_tile.mp h
    rw [←pow_add] at he
    have := positive_inj hd hz (by omega) (by omega) (by omega) (by omega) he
    omega
  rw [bands,card_union_of_disjoint hr,card_union_of_disjoint hl,innerRun,innerRun,
    tile_size hd hz (by simpa using hz) (by omega),
    tile_size hd hz (pow_ne_zero _ hz) (by omega),
    tile_size hd hz (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hz)) hz) (by omega)]
  omega

theorem top_build (hn : 5≤n) (ho : Odd n) (ht : m+7=3*n) (hN : m<N) :
    Realized n m 2 N := by
  obtain ⟨q,hq⟩ := ho
  have hh : q+1+q=n := by omega
  have hp : 0<N := by omega
  have hg := base_prim hp
  have hz := hg.ne_zero hp.ne'
  have hd := large_step hg le_rfl
  have he : apart (Margin.base N) (Margin.base N^(2*q)) (q+1) q := by
    intro i hi j hj he'
    rw [←pow_add] at he'
    have := hd.inj hz (by omega) (by omega) he'
    omega
  rw [←hh]
  exact center_realized (N:=N) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (pow_ne_zero _ hz) he (gap_in hp hg _ _ _)
    ((top_count (q:=q) (by omega) (by omega) hg).trans (by omega))

theorem mark_of (hn : 5≤n) (h : Realized n m 2 N) (hq : n=2*q+1)
    (he : Even m) (hr : m<N ∨ m+4=6*q) :
    ∃ A g c, Mark A g c q m N := by
  obtain ⟨P,rfl,he',hx,rfl,hv,ho⟩ := h
  obtain ⟨F,g,c,o⟩ := extract_duo ⟨he'.general,hx⟩ he' hn hv
  rw [show (P.card+1)/2=q+1 by omega,show P.card/2=q by omega] at o
  exact ⟨_,_,_,o,by rw [prod_card,card_codes_affine,←card_lines],exact_image ho F,he,hr⟩

theorem top_iff (hn : 5≤n) (ho : Odd n) (ht : m+7=3*n) :
    Realized n m 2 N ↔ m<N := by
  refine ⟨fun h => ?_,top_build hn ho ht⟩
  obtain ⟨q,hq⟩ := ho
  obtain ⟨A,g,c,o⟩ := mark_of hn h hq (Nat.even_iff.mpr (by omega)) (.inr (by omega))
  exact o.strict

end Turn.Span

end Directions
