/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Models

/-!
# Unique completion from ten points in arbitrary projective coordinates
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen

open _root_.Fourteen.Torsion Chord

variable {w : ℂ} {A B U : Finset ℂ} {F : Form}

/-- An arbitrary projective image of a fourteen-point configuration,
written in a common affine chart. Its entries need not be roots of unity. -/
def MaximalCopy (A : Finset ℂ) := ∃ C, Extremal C ∧ Projective A C

theorem Extremal.copy (ha : Extremal A) : MaximalCopy A := ⟨A,ha,Projective.refl A⟩

theorem MaximalCopy.chart (ha : MaximalCopy A) (hw : IsPrimitiveRoot w 60) :
    ∃ i G, Carries G A (model w i) := by
  obtain ⟨C,hc,he⟩ := ha
  obtain ⟨i,hi,_⟩ := (five_classes hw).2.2 C hc
  exact ⟨i,projective_carrier.mp (he.trans hi)⟩

/-- Every projectivity carrying ten or more vertices of one maximal
copy into another carries the full sets to each other. -/
theorem extend_ten (ha : MaximalCopy A) (hb : MaximalCopy B) (hf : F.Proper)
    (hu : U ⊆ A) (hc : 10 ≤ U.card) (he : ∀ u ∈ U, ∃ v ∈ B, F.Holds u v) :
    Carries F A B := by
  have hw := Apex.edge_root (show 0 < 60 by decide)
  let w := Apex.edge 60
  obtain ⟨i,G,hg⟩ := ha.chart hw
  obtain ⟨j,H,hh⟩ := hb.chart hw
  have h₀ : Set.InjOn (value G) ↑U := by
    intro x hx y hy h
    exact hg.proper.inject (hg.eval_mem (hu hx)).2 (by rw [h]; exact (hg.eval_mem (hu hy)).2)
  have h₁ : U.image (value G) ⊆ model w i :=
    image_subset_iff.mpr (fun _ h => (hg.eval_mem (hu h)).1)
  let T := compose H (compose F (swap G))
  have h₂ : T.Proper := compose_proper (compose_proper (swap_proper hg.proper) hf) hh.proper
  have h₃ : ∀ x ∈ U.image (value G), ∃ z ∈ model w j, T.Holds x z := by
    intro x hx
    obtain ⟨u,hu',rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,hv'⟩ := he u hu'
    obtain ⟨z,hz,hz'⟩ := hh.into _ hv
    exact ⟨_,hz,compose_holds (compose_holds (swap_iff.mpr (hg.eval_mem (hu hu')).2)
      hv') hz'⟩
  have hm := Packing.models hw h₂ h₁ (by rwa [card_image_of_injOn h₀]) h₃
  refine ⟨hf,hg.count.trans (hm.count.trans hh.count.symm),?_⟩
  intro x hx
  obtain ⟨u,hu',hg'⟩ := hg.into x hx
  obtain ⟨z,hz,hz'⟩ := hm.into u hu'
  obtain ⟨v,hv,hv'⟩ := hh.reverse.into z hz
  exact ⟨_,hv,Packing.left_chart (swap_proper hg.proper) (swap_iff.mpr hg')
    (Packing.right_chart hh.proper (swap_iff.mp hv') hz')⟩

/-- Any ten points lie in at most one projective copy of any of
the five models, even when the coordinates are arbitrary complex numbers. -/
theorem projective_ten_unique (ha : MaximalCopy A) (hb : MaximalCopy B)
    (hu : U ⊆ A) (hv : U ⊆ B) (hc : 10 ≤ U.card) : A = B := by
  let F : Form := ⟨0,1,1,0⟩
  have hf : F.Proper := by simp [F,Form.Proper]
  have ht : ∀ x ∈ U, ∃ y ∈ B, F.Holds x y :=
    fun x hx => ⟨x,hv hx,by simp [F,Form.Holds]⟩
  have h := extend_ten ha hb hf hu hc ht
  apply eq_of_subset_of_card_le _ h.count.ge
  intro x hx
  obtain ⟨y,hy,he⟩ := h.into _ hx
  rwa [hf.unique (show F.Holds x x by simp [F,Form.Holds]) he]

end Fourteen
