module

public import Directions.NearMinimum.ExtraRowsParallel

/-!
# An external row and an internal row have very few matching observers on the conic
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
namespace Stage
variable (a₀ : Stage P X I T D Q)
include a₀

theorem full : Full P X := by
  obtain ⟨f,hf,hx,ho⟩ := a₀.standard
  obtain ⟨z,hz⟩ := hf.equation
  have hq : z ≠ 0 := by
    intro h
    have hu : ∀ t, f t := fun t => (hz t).mp (by rw [h,map_zero])
    rcases hf with rfl | rfl | rfl
    · simpa using hu 0
    · have he : Complex.I.im=Complex.I.re^2 := hu Complex.I
      norm_num at he
    have he : (0:ℂ).re*(0:ℂ).im=1 := hu 0
    norm_num at he
  refine ⟨a₀.sub,z,hq,?_⟩
  ext p
  constructor
  · intro hp
    exact mem_filter.mpr ⟨a₀.sub hp,(hz _).mpr (hx p hp)⟩
  intro hp
  obtain ⟨hp,h⟩ := mem_filter.mp hp
  by_contra hn
  exact ho p (mem_sdiff.mpr ⟨hp,hn⟩) ((hz _).mp h)

theorem mixed (hi : i ∈ I) (hj : j ∈ I) (h : ¬ (T i).pts ⊆ X)
    (hd : sides (T i) ≠ sides (T j)) :
    (base X (T i) ∩ base X (T j)).card ≤ 4 := by
  let Y := (X \ (T i).pts).filter (fun p => ink (T i) p ∈ base X (T j))
  have hc : base X (T i) ∩ base X (T j) ⊆ Y.image (ink (T i)) := by
    intro w hw
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hw
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h₁
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hp,h₂⟩)
  apply ((card_le_card hc).trans card_image_le).trans
  have hs : Y ⊆ X := (filter_subset ..).trans sdiff_subset
  have ht := Tri.mem (a₀.cfg.proper _ hi)
  have he : OnConic ((T i).pts ∪ Y) := by
    apply matches_conic a₀.cfg.gen (a₀.cfg.proper _ hi) (a₀.cfg.proper _ hj) hd
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    obtain ⟨q,hq,he⟩ := mem_image.mp hp'
    have hx := (mem_sdiff.mp hp).2
    have hy := (mem_sdiff.mp hq).2
    exact ⟨q,matched hx hy ((ink_eq hx hy).mpr he.symm)⟩
  obtain ⟨Z,hZ,hsub⟩ := Observers.extend (union_subset ht (hs.trans a₀.sub)) he
  by_contra! hn
  have hh := hZ.same a₀.cfg.gen a₀.full
    (hn.trans_le (card_le_card (subset_inter (subset_union_right.trans hsub) hs)))
  exact h ((subset_union_left.trans hsub).trans hh.subset)

theorem same_first (hi : i ∈ I) (hj : j ∈ I) (hn : i≠j) (he : (T i).a=(T j).a) :
    Disjoint (base X (T i)) (base X (T j)) := by
  apply disjoint_left.mpr
  intro w hw hw'
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
  obtain ⟨q,hq,h⟩ := mem_image.mp hw'
  obtain ⟨hp,hu⟩ := mem_sdiff.mp hp
  obtain ⟨hq,hv⟩ := mem_sdiff.mp hq
  have hx := a₀.sub hp
  have hy := a₀.sub hq
  have h₁ := (Tri.outside hu).1
  have h₂ := (Tri.outside hv).1
  rw [←he] at h₂
  have hm : ray ((T i).a-p)=ray ((T j).a-q) := congrArg Prod.fst ((ink_eq hu hv).mpr h.symm)
  rw [←he] at hm
  have hpq := same_point a₀.cfg.gen (a₀.cfg.proper _ hi).1 hx hy h₁ h₂ hm
  subst q
  exact hn (a₀.cfg.fixed_observer hi hj hx hu hv h.symm)

end Stage

end CompleteViews

end Directions
