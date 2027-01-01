/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.ColumnBudget
public import Power31.Injective.LightRays

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

abbrev Class (x : State B) (L : ℝ) := labels x L × Finset (people x L)

def pocket (P : Finset (people x L)) (a : labels x L) (p : people x L) :=
  P.filter fun q => p=q ∨ joins x L p q a

def classes (P : Finset (people x L)) (J : Finset ℤ) : Finset (Class x L) :=
  (J.subtype fun t => t ∈ labels x L).biUnion fun a =>
    (P.filter fun p => ∃ q ∈ P, joins x L p q a).image fun p => (a,pocket P a p)

theorem pocket_iff : q ∈ pocket P a p ↔ q ∈ P ∧ (p=q ∨ joins x L p q a) := mem_filter

theorem pocket_clique (hx : Drawn x) (hq : q ∈ pocket P a p) (hr : r ∈ pocket P a p)
    (hne : q ≠ r) : joins x L q r a := by
  rcases (pocket_iff.mp hq).2 with rfl|hq'
  · exact (pocket_iff.mp hr).2.resolve_left hne
  rcases (pocket_iff.mp hr).2 with rfl|hr'
  · exact reverse hq'
  exact hx.join hq' hr' hne

theorem pocket_subset (hx : Drawn x) (hp : p ∈ pocket P a q) :
    pocket P a q ⊆ pocket P a p := by
  intro r hr
  exact pocket_iff.mpr ⟨(pocket_iff.mp hr).1,or_iff_not_imp_left.mpr (pocket_clique hx hp hr)⟩

theorem pocket_eq (hx : Drawn x) (hq : q ∈ P) (hp : p ∈ pocket P a q) :
    pocket P a q = pocket P a p := by
  refine Subset.antisymm (pocket_subset hx hp) (pocket_subset hx ?_)
  apply pocket_iff.mpr
  exact ⟨hq,(pocket_iff.mp hp).2.imp Eq.symm reverse⟩

variable {C D : Class x L}

theorem occurs (hp : p ∈ P) (hq : q ∈ P) (ha : a.val ∈ J) (he : joins x L p q a) :
    ∃ C ∈ classes P J, C.1 = a ∧ p ∈ C.2 ∧ q ∈ C.2 := by
  exact ⟨(a,pocket P a p),mem_biUnion.mpr ⟨a,mem_subtype.mpr ha,
    mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,q,hq,he⟩,rfl⟩⟩,rfl,pocket_iff.mpr ⟨hp,.inl rfl⟩,
      pocket_iff.mpr ⟨hq,.inr he⟩⟩

theorem shape (hC : C ∈ classes P J) :
    C.1.val ∈ J ∧ ∃ p ∈ P, C.2 = pocket P C.1 p ∧ ∃ q ∈ P, joins x L p q C.1 := by
  obtain ⟨a,ha,hC⟩ := mem_biUnion.mp hC
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hC
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  exact ⟨mem_subtype.mp ha,p,hp,rfl,he⟩

theorem inside (hC : C ∈ classes P J) : C.2 ⊆ P := by
  obtain ⟨_,p,_,hp,_⟩ := shape hC
  rw [hp]
  exact filter_subset _ _

theorem pair (hx : Drawn x) (hC : C ∈ classes P J) (hp : p ∈ C.2)
    (hq : q ∈ C.2) (hne : p ≠ q) : joins x L p q C.1 := by
  obtain ⟨_,r,_,hr,_⟩ := shape hC
  rw [hr] at hp hq
  exact pocket_clique hx hp hq hne

theorem partner (hx : Drawn x) (hC : C ∈ classes P J) (hp : p ∈ C.2) :
    ∃ q ∈ C.2, joins x L p q C.1 := by
  obtain ⟨_,r,hr,he,q,hq,ha⟩ := shape hC
  by_cases h : p = r
  · subst r
    exact ⟨q,he.symm ▸ (show q ∈ pocket P C.1 p from pocket_iff.mpr ⟨hq,.inr ha⟩),ha⟩
  have hr' : r ∈ C.2 := by rw [he]; exact pocket_iff.mpr ⟨hr,.inl rfl⟩
  exact ⟨r,hr',pair hx hC hp hr' h⟩

theorem same (hx : Drawn x) (hC : C ∈ classes P J) (hD : D ∈ classes P J)
    (hp : p ∈ C.2) (hp' : p ∈ D.2) (he : C.1 = D.1) : C = D := by
  obtain ⟨_,q,hq,hq',_⟩ := shape hC
  obtain ⟨_,r,hr,hr',_⟩ := shape hD
  rw [hq'] at hp
  rw [hr'] at hp'
  exact Prod.ext he (by rw [hq',hr',pocket_eq hx hq hp,pocket_eq hx hr hp',he])

theorem separated (hx : Drawn x) (P : Finset (people x L)) (J : Finset ℤ) :
    Separated (classes P J) Prod.snd := by
  apply separated_of
  intro C hC D hD p hp q hq hne hp' hq'
  exact same hx hC hD hp hp' (hx.unique (pair hx hC hp hq hne) (pair hx hD hp' hq' hne))

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
