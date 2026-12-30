/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Double

/-!
# A regular fifteen-gon retains seven of the fourteen inputs
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen


open Complex _root_.Fourteen.Torsion Chord
open scoped ComplexConjugate
variable {w : ℂ}

theorem thirty_primary (hw : IsPrimitiveRoot w 60) : model w 0 ⊆ roots 30 := by
  have hr : ∀ j ∈ labels 0, 60 ∣ j*30 := by decide
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact (TwelvePanel.root_iff hw (by decide : 0 < 30) j).mpr (hr _ hj)

theorem primary_seven (hw : IsPrimitiveRoot w 60) :
    ((model w 0).filter fun x => x ∈ roots 15).card = 7 := by
  let V := (labels 0).filter fun j => 60∣j*15
  have hi : Set.InjOn (fun j => w^j) ↑V :=
    fun _ h _ h' => hw.pow_inj (labels_range 0 _ (mem_filter.mp h).1)
      (labels_range 0 _ (mem_filter.mp h').1)
  have he : ((model w 0).filter fun x => x ∈ roots 15) = V.image (fun j => w^j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,h₁⟩ := mem_filter.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,(TwelvePanel.root_iff hw (by decide) j).mp h₁⟩,rfl⟩
    intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨hj,h₁⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_image_of_mem _ hj,(TwelvePanel.root_iff hw (by decide) j).mpr h₁⟩
  rw [he,card_image_of_injOn hi]
  unfold V
  decide

theorem sharp_seven : ∃ F : Form, F.Proper ∧ F.Mixed ∧ (torsion F).ncard = 14 ∧
    (panel F 15 30).card = 7 ∧ (panel F 30 30).card = 14 := by
  obtain ⟨w,hw⟩ : ∃ w : ℂ, IsPrimitiveRoot w 60 := ⟨_,Apex.edge_root (by decide)⟩
  let F := ray (primary w) (conj (primary w))
  have hf : F.Proper := pole_proper (primary_real hw).off
  have hg : F.Mixed := pole_mixed (primary_real hw).nz
  have g : Carries F (model w 0) (model w 0) := by
    refine ⟨hf,rfl,?_⟩
    intro x hx
    obtain ⟨y,hy,he⟩ := primary_cover hw x hx
    exact ⟨y,hy,ray_iff.mpr he⟩
  have ha := model_extremal hw 0
  have ht := g.canonical hg ha ha
  have he : panel F 30 30 = model w 0 := by
    refine Subset.antisymm (coe_subset.mp (ht ▸ panel_subset F (by decide : 0 < 30)
      (by decide : 0 < 30))) ?_
    intro x hx
    obtain ⟨y,hy,he⟩ := g.into _ hx
    exact mem_filter.mpr ⟨thirty_primary hw hx,y,thirty_primary hw hy,he⟩
  have he' : panel F 15 30 = ((model w 0).filter fun x => x ∈ roots 15) := by
    rw [←he]
    apply Subset.antisymm
    · exact fun _ hx => mem_filter.mpr ⟨panel_mono (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) hx,(mem_filter.mp hx).1⟩
    intro x hx
    obtain ⟨hz,hu⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hu,(mem_filter.mp hz).2⟩
  exact ⟨F,hf,hg,by rw [ht,Set.ncard_coe_finset,ha.1],he' ▸ primary_seven hw,
    by rw [he,ha.1]⟩

end Fourteen
