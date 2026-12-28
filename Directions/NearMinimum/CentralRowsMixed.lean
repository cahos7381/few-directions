module

public import Directions.NearMinimum.CentralRowsShape

/-!
# A mixed row contributes new labels except at a bounded number of points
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

variable {G : Type*} [CommGroup G] {α β γ δ : G}
namespace Focus
variable (F₀ : Focus P X I T D Q)
include F₀

theorem variable_reading (c : Chart X G) (hi : i ∈ I) (hm : i ∉ contained I T X) :
    Set.InjOn c.reading ↑(base X (T i)) := by
  intro u hu v hv he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hv
  obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
  obtain ⟨hq,hq'⟩ := mem_sdiff.mp hq
  obtain ⟨hp₁,hp₂,hp₃⟩ := Tri.outside hp'
  obtain ⟨hq₁,hq₂,hq₃⟩ := Tri.outside hq'
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg Prod.snd he
  simp only [Chart.reading,ink] at h₁ h₂
  obtain ⟨ha,hb,hc,hab,_⟩ := F₀.cfg.proper _ hi
  apply congrArg
  rcases F₀.exterior _ ha with hx|hx
  · have hy := (F₀.exterior _ hb).resolve_left (fun h => hab (hx.trans h.symm))
    rw [hx] at h₁
    exact c.vary hy hp hq hp₂ hq₂ h₁
  rcases F₀.exterior _ hb with hy|hy
  · rw [hy] at h₁
    exact c.vary' hx hp hq hp₁ hq₁ h₁
  rcases F₀.exterior _ hc with hz|hz
  · rw [hz] at h₂
    exact c.vary' hx hp hq hp₁ hq₁ h₂
  exact (hm (mem_filter.mpr ⟨hi,insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))⟩)).elim

theorem read_pure (c : Chart X G) (hj : J ⊆ contained I T X) :
    (colors P J T).image c.reading ⊆ (J.image fun i => c.shape (T i)) ∪
      (J.image fun i => Chart.square (c.shape (T i))) := by
  intro w hw
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
  obtain ⟨⟨i,p⟩,he,rfl⟩ := mem_image.mp ha
  obtain ⟨hi,hp,hn⟩ := at_row.mp he
  have hi' := (mem_filter.mp (hj hi)).2
  rcases F₀.exterior _ hp with hx|hx
  · change p=0 at hx
    subst p
    exact mem_union_right _ (mem_image.mpr ⟨i,hi,(c.central hi').symm⟩)
  exact mem_union_left _ (mem_image.mpr ⟨i,hi,(c.internal hi' hx hn).symm⟩)

end Focus

end CompleteViews

end Directions
