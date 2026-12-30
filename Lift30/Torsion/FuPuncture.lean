/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuTen

/-!
# A missing point determined by its thirteen companions
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

/-- Source sets of thirteen distinct torsion inputs with torsion images. -/
def Admissible13 (A : Finset ℂ) : Prop :=
  A.card = 13 ∧ ∃ F : Form, F.Proper ∧ F.Mixed ∧ (A : Set ℂ) ⊆ torsion F

theorem maximal_domain (hf : F.Proper) (hm : F.Mixed) (hh : 0 < h)
    (ha : A ⊆ dom F h) (hc : A.card = 13) : Extremal (dom F h) := by
  have ht := fourteen (graph_sample (h := h) hf hm) hh
  have he := dom_gap hh hf hm
  have h₁ := card_le_card ha
  have h₀ : (dom F h).card = 14 := by omega
  refine ⟨h₀,F,hf,hm,realization hh ?_ h₀ hf hm ?_⟩
  · exact filter_subset ..
  exact fun x hx => (mem_filter.mp hx).2

theorem admissible13_iff : Admissible13 A ↔ A.card = 13 ∧ ∃ B, Extremal B ∧ A ⊆ B := by
  constructor
  · rintro ⟨hc,F,hf,hm,ht⟩
    obtain ⟨h,hh,ha⟩ := common_order ht
    exact ⟨hc,_,maximal_domain hf hm hh ha hc,ha⟩
  rintro ⟨hc,B,⟨_,F,hf,hm,he⟩,ha⟩
  exact ⟨hc,F,hf,hm,he ▸ coe_subset.mpr ha⟩

theorem Admissible13.completion (ha : Admissible13 A) : ∃! B, Extremal B ∧ A ⊆ B := by
  obtain ⟨hc,B,hb,hs⟩ := admissible13_iff.mp ha
  exact ⟨B,⟨hb,hs⟩,fun _ hg => ten_unique hg.1 hb hg.2 hs (by omega)⟩

theorem Admissible13.puncture (ha : Admissible13 A) :
    ∃ B, Extremal B ∧ ∃ x ∈ B, B.erase x = A := by
  obtain ⟨hc,B,hb,hs⟩ := admissible13_iff.mp ha
  have hh := hb.1
  obtain ⟨x,hx,hx'⟩ := not_subset.mp (show ¬ B ⊆ A from fun h =>
    (show A.card < B.card by omega).not_ge (card_le_card h))
  exact ⟨B,hb,x,hx,(eq_of_subset_of_card_le (subset_erase.mpr ⟨hs,hx'⟩)
    (by rw [card_erase_of_mem hx,hc,hh])).symm⟩

theorem Extremal.erase (hb : Extremal B) (hu : u ∈ B) : Admissible13 (B.erase u) :=
  admissible13_iff.mpr ⟨by rw [card_erase_of_mem hu,hb.1],B,hb,erase_subset ..⟩

theorem Extremal.unit (ha : Extremal A) (hu : u ∈ A) : ‖u‖ = 1 := by
  obtain ⟨_,F,_,_,he⟩ := ha
  obtain ⟨h,hh,hu'⟩ := (show u ∈ torsion F from he.symm ▸ hu).1
  exact roots_unit hh ((mem_roots hh).mpr hu')

theorem Extremal.carries (ha : Extremal A) (hf : F.Proper) (hm : F.Mixed)
    (hc : C.card = 13) (hs : C ⊆ A) (ht : (C : Set ℂ) ⊆ torsion F) :
    torsion F = (A : Set ℂ) := by
  obtain ⟨h,hh,he⟩ := realized hf hm
  have hu : C ⊆ dom F h := coe_subset.mp (he ▸ ht)
  rw [he, ten_unique (maximal_domain hf hm hh hu hc) ha hu hs (by omega)]

end Directions.BandGap.Lift.Fu
