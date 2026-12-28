module

public import Directions.NearMinimum.ProgressionEnergy

/-!
# Maximizing the number of complete observations through a given row
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Observers

open Corners Grid Views Views.Spread Dilations
open scoped Classical

variable {P S O X Y : Finset ℂ} {a b d : Tri} {p q x y u v z w : ℂ}
    {I J : Finset ℕ} {V U : ℕ → Finset ℂ} {T : ℕ → Tri}
    {i j n m N r c K L H h g B M : ℕ} {k : Key} {F : PlaneMap}
    {e f : ℕ × ℂ}
    {D : Finset ℝ} {Z : Finset Direction} {A b₀ H₀ : ℕ}
    {G W : ℕ → Finset ℂ} {R J₀ C : ℕ}

structure Full (P X : Finset ℂ) : Prop where
  sub : X ⊆ P
  equation : ∃ z : Coeff, z ≠ 0 ∧ X = locus P z

theorem Full.conic (hx : Full P X) : OnConic X := by
  obtain ⟨_,z,hz,rfl⟩ := hx
  exact conic_locus hz

theorem Full.same (hp : General P) (hx : Full P X) (hy : Full P Y)
    (hh : 5 ≤ (X ∩ Y).card) : X=Y :=
  Rich.trace.five (O:=P) (Or.inl ⟨hp.mono hx.sub,hx.equation⟩)
    (Or.inl ⟨hp.mono hy.sub,hy.equation⟩) hh

theorem extend (hs : S ⊆ P) (he : OnConic S) : ∃ X, Full P X ∧ S ⊆ X := by
  obtain ⟨z,hz,h⟩ := on_conic.mp he
  exact ⟨locus P z,⟨locus_subset ..,z,hz,rfl⟩,fun _ hm => mem_filter.mpr ⟨hs hm,h _ hm⟩⟩

structure Best (P : Finset ℂ) (d : Tri) (V X : Finset ℂ) : Prop where
  support : Full P X
  through : d.pts ⊆ X
  maximum : ∀ Y ⊆ V, OnConic (d.pts ∪ Y) → Y.card ≤ (V ∩ X).card

theorem choose_best (hd : d.Proper P) (hs : S ⊆ P) :
    ∃ X, Best P d S X := by
  let A := S.powerset.filter fun Y => OnConic (d.pts ∪ Y)
  have ha : A.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),Trace.five ?_⟩⟩
    rw [union_empty,Tri.card hd]
    decide
  obtain ⟨Y,hy,hm⟩ := exists_max_image A Finset.card ha
  obtain ⟨hY,he⟩ := mem_filter.mp hy
  have ht := mem_powerset.mp hY
  obtain ⟨X,hx,hu⟩ := extend (union_subset (Tri.mem hd) (ht.trans hs)) he
  refine ⟨X,hx,subset_union_left.trans hu,?_⟩
  intro Z hz he'
  exact (hm _ (mem_filter.mpr ⟨mem_powerset.mpr hz,he'⟩)).trans
    (card_le_card (subset_inter ht (subset_union_right.trans hu)))

end Observers

end Directions
