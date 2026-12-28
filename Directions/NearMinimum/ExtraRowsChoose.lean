module

public import Directions.NearMinimum.ExtraRowsBasis

/-!
# A usable coordinate in every ordered triangle
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

theorem different_axis (hp : General P) (ha : a.Proper P) (hne : p ≠ 0) :
    ∃ x ∈ a.pts, x ≠ 0 ∧ p^2≠x^2 := by
  by_contra! h
  let S : Finset ℂ := {0,p,-p}
  have ht : a.pts ⊆ S := by
    intro x hx
    by_cases he : x=0
    · exact mem_insert.mpr (Or.inl he)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h x hx he) with h|h
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl h.symm))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton.mpr (by rw [h,neg_neg])))
  have hs : S ⊆ P := (eq_of_subset_of_card_le ht
    (by rw [Tri.card ha];exact components_le (0,p,-p))).symm.subset.trans (Tri.mem ha)
  exact hne (Progressions.no_ap hp (hs (by simp [S] : p ∈ S)) (hs (by simp [S] : -p ∈ S))
    (hs (by simp [S] : 0 ∈ S)) (by simp))

theorem coordinate (hx : x ∈ a.pts) :
    ∃ f : Color → ℂ, (∀ p, f (ink a p)=fan x p) ∧
      ∀ (b : Tri) (p : ℂ), f (ink b p) ∈ b.pts.image (fan p) := by
  simp only [Tri.pts,mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨Prod.fst,fun _ => code_sub_swap ..,fun b _ => mem_image_of_mem _
      (show b.a ∈ b.pts by simp [Tri.pts])⟩
  · exact ⟨fun w => w.2.1,fun _ => code_sub_swap ..,fun b _ => mem_image_of_mem _
      (show b.b ∈ b.pts by simp [Tri.pts])⟩
  exact ⟨fun w => w.2.2,fun _ => code_sub_swap ..,fun b _ => mem_image_of_mem _
    (show b.c ∈ b.pts by simp [Tri.pts])⟩

theorem project (hp : General P) (ha : a.Proper P) (hs : X ⊆ P) (hx : x ∈ a.pts) :
    (column (contained I T X) T p ∩ base X a).card ≤ (X.image (fan p) ∩
      ((X \ a.pts).image (fan x))).card := by
  obtain ⟨f,hf,hu⟩ := coordinate hx
  apply card_le_card_of_injOn f
  · intro w hw
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hw
    apply mem_inter.mpr
    constructor
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h₁
      exact image_mono _ (mem_filter.mp hi).2 (hu (T i) p)
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h₂
    rw [hf]
    exact mem_image_of_mem _ hz
  intro w hw w' hw' he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp (mem_inter.mp hw).2
  obtain ⟨z,hz,rfl⟩ := mem_image.mp (mem_inter.mp hw').2
  rw [hf,hf] at he
  have hn : x ∉ X \ a.pts := fun h => (mem_sdiff.mp h).2 hx
  exact congrArg (ink a) (hp.fan_injective (Tri.mem ha hx) (sdiff_subset.trans hs) hn hy hz he)

end CompleteViews

end Directions
