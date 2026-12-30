/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.CountCriterion

/-!
# Existence and uniqueness of canonical omission sets
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion Chord

/-- Subsets of extremal configurations. At size ten this is a proper subclass
of the sets admitting a mixed torsion witness. -/
def Within (s : ℕ) (A : Finset ℂ) : Prop :=
  A.card = s ∧ ∃ B, Extremal B ∧ A ⊆ B

def Admissible (s : ℕ) (A : Finset ℂ) : Prop :=
  A.card = s ∧ ∃ F : Form, F.Proper ∧ F.Mixed ∧ (A : Set ℂ) ⊆ torsion F

theorem admissible_iff_within {s : ℕ} (hs : 11 ≤ s) : Admissible s = Within s := by
  funext A
  apply propext
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl,((completion_iff hs).mp h).exists⟩
  rintro ⟨h,B,⟨_,F,hf,hg,he⟩,ha⟩
  exact ⟨h,F,hf,hg,he ▸ coe_subset.mpr ha⟩

namespace Count

variable {gal : Bool} {w : ℂ} {S T : Finset ℕ} {i j : Fin 5} {d : ℕ} {A : Finset ℂ}

theorem some_good (hw : IsPrimitiveRoot w 60) (hd : d≤4) (hs : S ⊆ labels i) (hc : S.card=d)
    (gal : Bool) : ∃ T ∈ good gal i d, Rel gal (piece w i S) (piece w i T) := by
  let X := ((labels i).powersetCard d).filter (fun U => Rel gal (piece w i S) (piece w i U))
  have hmem : S ∈ X := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hs,hc⟩,Rel.refl ..⟩
  obtain ⟨T,ht,he⟩ := exists_min_image X mask ⟨_,hmem⟩
  obtain ⟨ht,he'⟩ := mem_filter.mp ht
  obtain ⟨ht,hc'⟩ := mem_powersetCard.mp ht
  refine ⟨T,mem_good.mpr ⟨ht,hc',?_⟩,he'⟩
  apply (best_iff hw ht (hc'.trans_le hd)).mpr
  exact fun U hu hU h => he U (mem_filter.mpr
    ⟨mem_powersetCard.mpr ⟨hu,hU.trans hc'⟩,he'.trans h⟩)

theorem good_unique (hw : IsPrimitiveRoot w 60) (hd : d≤4)
    (hs : S ∈ good gal i d) (ht : T ∈ good gal i d)
    (he : Rel gal (piece w i S) (piece w i T)) : S=T := by
  obtain ⟨hs,hc,h₁⟩ := mem_good.mp hs
  obtain ⟨ht,hc',h₂⟩ := mem_good.mp ht
  apply mask_inj
  exact le_antisymm ((best_iff hw hs (hc.trans_le hd)).mp h₁ T ht (hc'.trans hc.symm) he)
    ((best_iff hw ht (hc'.trans_le hd)).mp h₂ S hs (hc.trans hc'.symm) he.symm)

abbrev Code := Σ _ : Fin 5, Finset ℕ

def book (gal : Bool) (d : ℕ) : Finset Code :=
  (rows gal).sigma fun i => good gal i d

def showCode (w : ℂ) (a : Code) : Finset ℂ := piece w a.1 a.2

theorem valid (hw : IsPrimitiveRoot w 60) {a : Code} (ha : a ∈ book gal d) :
    Within (14-d) (showCode w a) := by
  obtain ⟨hs,hc,_⟩ := mem_good.mp (mem_sigma.mp ha).2
  exact ⟨by rw [showCode,piece_card hw hs,hc],_,model_extremal hw a.1,piece_sub ..⟩

theorem unique (hw : IsPrimitiveRoot w 60) (hd : d≤4)
    {a b : Code} (ha : a ∈ book gal d) (hb : b ∈ book gal d)
    (he : Rel gal (showCode w a) (showCode w b)) : a=b := by
  obtain ⟨i,S⟩ := a
  obtain ⟨j,T⟩ := b
  obtain ⟨hi,hs⟩ := mem_sigma.mp ha
  obtain ⟨hj,ht⟩ := mem_sigma.mp hb
  obtain ⟨hs',hc,_⟩ := mem_good.mp hs
  have h₀ : 10 ≤ (piece w i S).card := by rw [piece_card hw hs',hc];omega
  have h₁ : i=j := rows_eq hw hi hj (he.extend (piece_sub ..) (piece_sub ..) hw h₀)
  subst j
  have h₂ : S=T := good_unique hw hd hs ht he
  subst T
  rfl

theorem all (hw : IsPrimitiveRoot w 60) (hd : d≤4) (gal : Bool)
    (ha : Within (14-d) A) : ∃ a ∈ book gal d, Rel gal A (showCode w a) := by
  obtain ⟨hc,B,hb,hs⟩ := ha
  obtain ⟨i,hi,σ,hσ,he⟩ := chart hw gal hb
  obtain ⟨F,g⟩ := projective_carrier.mp he
  let X := (A.image σ).image (value F)
  have hg := g.restrict (image_mono (⇑σ) hs)
  have h₀ : Rel gal A X := ⟨σ,hσ,projective_carrier.mpr ⟨F,hg⟩⟩
  obtain ⟨S,hu,hv,ht⟩ := piece_exists hw (g.image_mem (image_mono (⇑σ) hs)).1
  have h₁ : X.card = 14-d := hg.count.symm.trans
    ((card_image_of_injective _ σ.injective).trans hc)
  have h₂ : S.card = d := by rw [hv,h₁];omega
  obtain ⟨T,hT,h⟩ := some_good hw hd hu h₂ gal
  have h₃ : X = piece w i S := ht
  rw [h₃] at h₀
  exact ⟨⟨i,T⟩,mem_sigma.mpr ⟨hi,hT⟩,h₀.trans h⟩

end Count

end Fourteen
