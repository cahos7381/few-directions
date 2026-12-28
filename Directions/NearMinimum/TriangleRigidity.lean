module

public import Directions.NearMinimum.RidgeRowsPolygon

/-!
# A two-sided classification of dense complete triangle observations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Views.Spread CompleteViews
open scoped Classical

variable {P : Finset ℂ} {I : Finset ℕ} {T : ℕ → Tri} {k d D n : ℕ}

/-- The hypotheses r ≥ n and K ≤ 2n forcing a conic are sharp
in the integer value of r, even with room left in the record budget. -/
theorem one_short_of_conic (hn : 8≤n) :
    ∃ (P : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri), P.card=n ∧ General P ∧
      (∀ i ∈ I, (T i).Proper P) ∧ Set.InjOn T ↑I ∧ I.card=n-1 ∧
      (observations I T (available P T)).card=2*(n-1) ∧
      (innerPoints P).card=1 ∧ ¬OnConic P := by
  obtain ⟨P,A,I,T,_,hp,cfg,hi,he,hc⟩ := short_one hn
  exact ⟨P,I,T,hp.size,cfg.gen,cfg.proper,cfg.unique,hi,he,hp.inner,hc⟩

/-- For a single budget unit the point set may consist of several orbits,
and the rows are rotations of just one ordered triangle. -/
theorem complete_triangle_cyclic_iff (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hd : 0<d) (hr : P.card ≤ d*I.card)
    (hn : max (capacityLimit 1) (max (closureBound d 1) (19*d)) < P.card) :
    (observations I T (available P T)).card ≤ P.card ↔
      ∃ (F : PlaneMap) (l : ℕ), l ≤ P.card ∧ I.card ≤ l ∧
        modelRows (P.image F) I (transform F T) l 1 := by
  have cfg : Config P I T := ⟨hp,ht,hi⟩
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hn
  obtain ⟨hu,hv⟩ := max_lt_iff.mp hb
  constructor
  · intro hc
    have h₀ : 19≤I.card := by
      apply Nat.le_of_mul_le_mul_left _ hd
      rw [mul_comm]
      exact hv.le.trans hr
    have hs : Board.Ample P I 1 :=
      ⟨(le_max_right ..).trans_lt ha,by simpa using h₀⟩
    obtain ⟨_,⟨F,l,hl,hi',hh⟩,_⟩ := cfg.classified (by decide) hd hr hs
      (by rw [one_mul];exact hc) hu
    exact ⟨F,l,hl,by simpa using hi',hh⟩
  rintro ⟨F,l,_,_,hh⟩
  have hc := hh.bound (cfg.move F)
  rw [color_move,card_image_of_injective _ F.injective,one_mul,←size] at hc
  exact hc

/-- Above a fixed additive margin from the previous multiple, there is
exactly one polygon, with at most D rotation classes of ordered rows. -/
theorem complete_triangle_polygon_iff (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hD : 2≤D) (hr : (D-1)*P.card+19 ≤ I.card)
    (hn : capacityLimit D < P.card) :
    (observations I T (available P T)).card ≤ D*P.card ↔
      ∃ F : PlaneMap, P.image F=Directions.roots P.card ∧
        modelRows (P.image F) I (transform F T) P.card D := by
  have cfg : Config P I T := ⟨hp,ht,hi⟩
  obtain ⟨hn,hq⟩ := max_lt_iff.mp hn
  constructor
  · intro hc
    have ha : P.card ≤ 1*I.card := by
      rw [one_mul]
      exact (Nat.le_mul_of_pos_left _ (by omega : 0<D-1)).trans ((Nat.le_add_right _ _).trans hr)
    have hh := Nat.mul_le_mul_right P.card (show D≤2*(D-1) by omega)
    exact (cfg.classified (by omega : 0<D) (by decide : 0<1) ha ⟨hq,hr⟩ hc hn).2.2
      (by linarith only [hh,hr])
  rintro ⟨F,_,hm⟩
  have hc := hm.bound (cfg.move F)
  rw [color_move,card_image_of_injective _ F.injective,←size] at hc
  exact hc

/-- Even a single missing record forces an almost full unit of row loss. -/
theorem complete_triangle_jump (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hD : 2≤D) (hn : capacityLimit D < P.card)
    (hc : (observations I T (available P T)).card < D*P.card) :
    I.card ≤ (D-1)*P.card+18 := by
  by_contra! h
  have cfg : Config P I T := ⟨hp,ht,hi⟩
  have ha : P.card ≤ 1*I.card := by
    rw [one_mul]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0<D-1)).trans (by omega)
  obtain ⟨hn,hq⟩ := max_lt_iff.mp hn
  have he := (cfg.classified (by omega : 0<D) (by decide : 0<1) ha
    ⟨hq,by omega⟩ hc.le hn).1
  exact hc.ne he

end Directions
