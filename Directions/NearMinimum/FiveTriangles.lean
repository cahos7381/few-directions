module

public import Directions.NearMinimum.ShortRowsCounter

/-!
# A sharp five-row theorem with a small explicit point threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Views.Spread CompleteViews
open scoped Classical

variable {P : Finset ℂ} {I : Finset ℕ} {T : ℕ → Tri} {k d D n s : ℕ}

/-- For three or more rows, the conic contains all the row vertices
and misses at most s points if the record budget is n-3+s. -/
theorem short_record_hub (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hr : 3≤I.card) (hn : 2*s+4<P.card)
    (hc : (observations I T (available P T)).card+3 ≤ P.card+s) :
    ∃ X ⊆ P, OnConic X ∧ P.card ≤ X.card+s ∧ (∀ i ∈ I, (T i).pts ⊆ X) ∧
      (X≠P → I.card < s+2 ∨ (I.card=s+2 ∧ Even I.card ∧ Even P.card)) := by
  have h : Narrow P I T s := ⟨⟨hp,ht,hi⟩,by rw [←size];exact hc,hn⟩
  obtain ⟨X,hX⟩ := h.hub hr
  refine ⟨X,hX.full.sub,hX.full.conic,hX.size,hX.vertices,?_⟩
  intro hne
  have hx : ¬P ⊆ X := fun hu => hne (Subset.antisymm hX.full.sub hu)
  obtain ⟨p,hp⟩ := sdiff_nonempty.mpr hx
  have hu := h.bound hX hp (by omega)
  rcases lt_or_ge I.card (s+2) with hb|hb
  · exact Or.inl hb
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<I.card by omega)
  obtain ⟨j,hj,h₁,h₂,h₃⟩ := h.equal_pair hX hp hb hi
  exact Or.inr ⟨hu.antisymm hb,h.rows_even hX hp hb,h.point_parity hi hj h₁ h₂ h₃⟩

/-- A direct exact statement with no unspecified large-n requirement. -/
theorem five_triangles_conic (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hr : 5≤I.card) (hn : 11≤P.card)
    (hc : (observations I T (available P T)).card ≤ P.card) : OnConic P := by
  have h : Narrow P I T 3 := ⟨⟨hp,ht,hi⟩,by rw [←size];exact Nat.add_le_add_right hc 3,by omega⟩
  exact h.at_one hr le_rfl

/-- The threshold of five cannot be lowered, for arbitrarily large orders. -/
theorem four_triangles_off_conic (hn : 8≤n) (hd : 6∣n-1) :
    ∃ (P : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri), P.card=n ∧ General P ∧
      (∀ i ∈ I, (T i).Proper P) ∧ Set.InjOn T ↑I ∧ I.card=4 ∧
      (observations I T (available P T)).card=n ∧ (innerPoints P).card=1 ∧ ¬OnConic P := by
  obtain ⟨P,A,I,T,_,ha,cfg,hi,hc,he⟩ :=
    Library.obstruction hn hd (by decide : 1≤4) (by decide)
  rw [Nat.sub_add_cancel (by omega : 4≤n)] at hc
  exact ⟨P,I,T,ha.size,cfg.gen,cfg.proper,cfg.unique,hi,hc,ha.inner,he⟩

/-- At n=1 mod 6 the capacity at budget n outside the conic case is exactly four. -/
theorem off_conic_four_maximum (hn : 11≤n) (hd : 6∣n-1) :
    IsGreatest {r : ℕ | ∃ P I T, P.card=n ∧ Config P I T ∧ I.card=r ∧
      (data P I T).card≤n ∧ ¬OnConic P} 4 := by
  constructor
  · obtain ⟨P,I,T,hh,hp,ht,hi,hr,hc,_,he⟩ := four_triangles_off_conic (by omega : 8≤n) hd
    exact ⟨P,I,T,hh,⟨hp,ht,hi⟩,hr,hc.le,he⟩
  rintro r ⟨P,I,T,ha,cfg,hi,hc,he⟩
  subst n r
  by_contra! h
  exact he (five_triangles_conic cfg.gen cfg.proper cfg.unique h hn hc)

theorem short_triangle_iff (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hn : 2*s+10<P.card) (hr : 2*s+19≤I.card) :
    (observations I T (available P T)).card ≤ P.card+s ↔
      ∃ (F : PlaneMap) (Y : Finset ℂ) (l : ℕ), P.image F ⊆ Y ∧ Y.card≤P.card+s ∧
        I.card≤l ∧ l ∣ Y.card ∧ modelRows Y I (transform F T) l 1 :=
  (show Config P I T from ⟨hp,ht,hi⟩).short_iff hn hr

theorem short_triangle_size (hp : General P) (ht : ∀ i ∈ I, (T i).Proper P)
    (hi : Set.InjOn T ↑I) (hn : 2*s+10<P.card) (hr : 2*s+19≤I.card)
    (hc : (observations I T (available P T)).card ≤ P.card+s) :
    ∃ (F : PlaneMap) (Y : Finset ℂ) (l : ℕ), P.image F ⊆ Y ∧ I.card≤l ∧ l ∣ Y.card ∧
      (observations I T (available P T)).card=Y.card ∧ modelRows Y I (transform F T) l 1 :=
  (show Config P I T from ⟨hp,ht,hi⟩).classify_short hn hr hc

end Directions
