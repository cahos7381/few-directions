/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Transverse.CGSharpDTemplate

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical.ComplexGap.SharpD

/-! Exact direction count as the union of two finite sets with a short list of
additional off-line labels. -/

variable {d : ℕ} {q : ℂ} {v : Fin d → ℂ} {A : Finset ℂ} {p z : Point}

def labels (A : Finset ℂ) (q : ℂ) (v : Fin d → ℂ) :=
  insert none ((hull A q v ∪ extras q v).image some)

theorem baseline_label (hq : q≠0) (hp : p∈template q v) (hz : z∈baseline A) :
    ComplexGap.slope p z ∈ labels A q v := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  apply mem_insert_of_mem
  rcases template_mem.mp hp with rfl|⟨b,hb,rfl⟩
  · rw [slope_apex hq]
    exact mem_image_of_mem _ (mem_union_left _ (mem_hull.mpr (Or.inl ⟨x,hx,rfl⟩)))
  rw [slope_row]
  exact mem_image_of_mem _ (mem_union_left _ (mem_hull.mpr (Or.inr ⟨x,hx,b,hb,rfl⟩)))

theorem row_label (hq : q≠0) (hn : q≠1) {b : ℂ} (hb : b∈steps v) :
    ComplexGap.slope (row b) (apex q)∈labels A q v := by
  rw [slope_cross hq hn]
  exact mem_insert_of_mem (mem_image_of_mem _ (mem_union_right _ (mem_image_of_mem _ hb)))

theorem template_label (hq : q≠0) (hn : q≠1) (hp : p∈template q v) (hz : z∈template q v) :
    ComplexGap.slope p z ∈ labels A q v := by
  rcases template_mem.mp hp with rfl|⟨b,hb,rfl⟩ <;>
    rcases template_mem.mp hz with rfl|⟨c,hc,rfl⟩
  · simp [ComplexGap.slope,labels]
  · rw [slope_symm]
    exact row_label hq hn hc
  · exact row_label hq hn hb
  simp [ComplexGap.slope,row,labels]

theorem direction_subset (A : Finset ℂ) (hq : q≠0) (hn : q≠1) (v : Fin d → ℂ) :
    directions (scene A (template q v))⊆labels A q v := by
  intro s hs
  obtain ⟨⟨p,z⟩,hm,rfl⟩ := mem_image.mp hs
  obtain ⟨hp,hz,_⟩ := mem_offDiag.mp hm
  change ComplexGap.slope p z ∈ labels A q v
  rcases mem_union.mp hp with hp|hp <;> rcases mem_union.mp hz with hz|hz
  · change p∈baseline A at hp
    change z∈baseline A at hz
    obtain ⟨x,_,he⟩ := mem_image.mp hp
    obtain ⟨y,_,he'⟩ := mem_image.mp hz
    rw [←he,←he']
    simp [ComplexGap.slope,labels]
  · rw [slope_symm]
    exact baseline_label hq hz hp
  · exact baseline_label hq hp hz
  exact template_label hq hn hp hz

theorem label_subset (hk : 2≤A.card) (hq : q≠0) (hn : q≠1) (v : Fin d → ℂ) :
    labels A q v⊆directions (scene A (template q v)) := by
  let T := template q v
  have h₀ (b) (hb : b∈steps v) : row b∈T := template_mem.mpr (Or.inr ⟨b,hb,rfl⟩)
  have h₁ : apex q∈T := mem_insert_self ..
  have h₂ (p) (hp : p∈T) (x) (hx : x∈A) :
      ComplexGap.slope p (x,0)∈directions (scene A T) := by
    exact mem_image.mpr ⟨(p,(x,0)),mem_offDiag.mpr ⟨mem_union_right _ hp,
      mem_union_left _ (mem_image_of_mem _ hx),fun h =>
        template_nonzero hq hp (congrArg Prod.snd h)⟩,rfl⟩
  intro s hs
  rcases mem_insert.mp hs with rfl|hs
  · exact horizontal_mem _ hk
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  rcases mem_union.mp hx with hx|hx
  · rcases mem_hull.mp hx with ⟨a,ha,rfl⟩|⟨a,ha,b,hb,rfl⟩
    · rw [←slope_apex hq]
      exact h₂ _ h₁ a ha
    rw [←slope_row]
    exact h₂ _ (h₀ b hb) a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
  rw [←slope_cross hq hn]
  exact mem_image.mpr ⟨(row b,apex q),mem_offDiag.mpr ⟨mem_union_right _ (h₀ b hb),
    mem_union_right _ h₁,fun h => hn (inv_eq_one.mp (congrArg Prod.snd h.symm))⟩,rfl⟩

theorem direction_eq (hk : 2≤A.card) (hq : q≠0) (hn : q≠1) (v : Fin d → ℂ) :
    directions (scene A (template q v))=labels A q v :=
  Subset.antisymm (direction_subset _ hq hn _) (label_subset hk hq hn _)

theorem direction_count (hk : 2≤A.card) (hq : q≠0) (hn : q≠1) (v : Fin d → ℂ) :
    (directions (scene A (template q v))).card =
      A.card+joint A q v+(extras q v \ hull A q v).card+1 := by
  have he : (hull A q v ∪ extras q v).card =
      (hull A q v).card+(extras q v \ hull A q v).card := by
    conv_lhs => rw [←union_sdiff_self_eq_union]
    exact card_union_of_disjoint
      (disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp hy).2 hx))
  rw [direction_eq hk hq hn,labels,card_insert_of_notMem (by simp),
    card_image_of_injective _ (Option.some_injective _),he,hull_card]

theorem price_eq (hk : 2≤A.card) (hq : q≠0) (hn : q≠1) (v : Fin d → ℂ) :
    excess A (template q v) = joint A q v+(extras q v \ hull A q v).card := by
  rw [excess,direction_count hk hq hn]
  omega

theorem price_bounds (hk : 2≤A.card) (hq : q≠0) (hn : q≠1) (v : Fin d → ℂ) :
    joint A q v ≤ excess A (template q v) ∧ excess A (template q v) ≤ joint A q v+(d+1) := by
  rw [price_eq hk hq hn]
  exact ⟨Nat.le_add_right ..,Nat.add_le_add_left ((card_le_card sdiff_subset).trans
    (card_image_le.trans (steps_card v))) _⟩

end Directions.Critical.ComplexGap.SharpD
