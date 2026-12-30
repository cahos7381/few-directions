/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Eleven
public import Fourteen.TwoCosets

/-!
# Extremal completion on both sides of a projectivity
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion

variable {A B : Finset ℂ} {F : Form} {h k : ℕ} {x y : ℂ}

theorem full_graph (hf : F.Proper) (hg : F.Mixed) (hc : 11 ≤ (torsion F).ncard) :
    ∃ A B : Finset ℂ, Extremal A ∧ Extremal B ∧ Carries F A B ∧
      torsion F = (A : Set ℂ) ∧ torsion (swap F) = (B : Set ℂ) := by
  obtain ⟨A,hA,he⟩ := extremal_from_eleven hf hg hc
  obtain ⟨m,hm,hs⟩ := common_order (F:=F) (U:=A) (by rw [he])
  have h₁ : ∀ u ∈ A, value F u ∈ roots m ∧ F.Holds u (value F u) := by
    intro u hu
    obtain ⟨v,hv,ht⟩ := (mem_filter.mp (hs hu)).2
    rw [value_eq hf ht]
    exact ⟨hv,ht⟩
  let B := A.image (value F)
  have h₂ : B.card = A.card := card_image_of_injOn ((graph_sample hf hg).hj.mono
    (coe_subset.mpr hs))
  have h₃ : Carries F A B :=
    ⟨hf,h₂.symm,fun u hu => ⟨_,mem_image_of_mem _ hu,(h₁ u hu).2⟩⟩
  have h₄ : torsion (swap F) = (B : Set ℂ) :=
    realization hm (image_subset_iff.mpr fun u hu => (h₁ u hu).1) (h₂.trans hA.1)
      (swap_proper hf) (swap_mixed hg) (by
        intro v hv
        obtain ⟨u,hu,ht⟩ := h₃.reverse.into _ hv
        exact ⟨u,(mem_filter.mp (hs hu)).1,ht⟩)
  exact ⟨A,B,hA,⟨h₂.trans hA.1,_,swap_proper hf,swap_mixed hg,h₄⟩,h₃,he,h₄⟩

/-- Vertices of the first polygon with their image in the second. -/
def panel (F : Form) (h k : ℕ) : Finset ℂ :=
  (roots h).filter fun u => ∃ v ∈ roots k, F.Holds u v

theorem panel_subset (F : Form) (hh : 0 < h) (hk : 0 < k) :
    (panel F h k : Set ℂ) ⊆ torsion F := by
  intro u hu
  obtain ⟨hx,v,hy,hv⟩ := mem_filter.mp hu
  exact ⟨⟨h,hh,(mem_roots hh).mp hx⟩,v,⟨k,hk,(mem_roots hk).mp hy⟩,hv⟩

theorem Carries.panel_eq (g : Carries F A B) (hg : F.Mixed) (ha : Extremal A) (hb : Extremal B)
    (hh : 0 < h) (hk : 0 < k) : panel F h k = restriction F A h k 1 1 := by
  ext x
  constructor
  · intro hx
    have hs := panel_subset F hh hk hx
    rw [g.canonical hg ha hb] at hs
    obtain ⟨hu,v,hv,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hs,(mem_roots hh).mp hu,by rw [value_eq g.proper he, (mem_roots hk).mp hv]⟩
  intro hx
  obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(mem_roots hh).mpr h₁,_,(mem_roots hk).mpr h₂,(g.eval_mem hx).2⟩

end Fourteen
