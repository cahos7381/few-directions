/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Flows.HiddenList
public import Frontier.Windows.AngleChord

/-!
# Actual directions of a parallelogram and a pencil
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Hidden


open Wiring Rank.Projection Angles

variable {P Y : Finset ℂ} {x u y v z p : ℂ} {D W : Finset ℝ} {e t : ℝ}

theorem crossing (hu : x.re ≠ u.re) (hy : x.re ≠ y.re) (hy' : u.re ≠ y.re) :
    (slope x u - slope u y)*(u.re-x.re) =
      (slope x y-slope u y)*(y.re-x.re) := by
  linear_combination chord_equation hu - chord_equation hy + chord_equation hy'

theorem projected (hxy : x.re ≠ y.re) (h : level e y = t) :
    (slope x y-e)*(y.re-x.re) = t-level e x := by
  unfold level at h ⊢
  linear_combination chord_equation hxy + h

theorem observed (hx : x ∈ P) (hu : u ∈ P) (hne : x ≠ u) :
    slope x u ∈ slopeSet P := by
  have he : Wiring.Edge P (tick P x u) x u := ⟨hx,hu,hne,rfl⟩
  rw [←he.tilt_eq]
  exact (tilt_rank he.bound).1

theorem rectangle (D : Finset ℝ) (hu : x.re ≠ u.re) (hy : x.re ≠ y.re)
    (hu' : u.re ≠ y.re) (hv : x.re ≠ v.re)
    (he : v-u = y-x) (ha : slope x y ∈ W)
    (hb : slope u y ∈ W) (hc : slope x v ∈ W) (hn : slope x y ≠ slope u y) :
    slope x u ∈ allowed D W := by
  refine para_mem D ha hb hc (recover_para (sub_ne_zero.mpr hu.symm) (crossing hu hy hu') ?_ hn)
  have h₁ := congrArg Complex.re he
  have h₂ := congrArg Complex.im he
  simp only [Complex.sub_re,Complex.sub_im] at h₁ h₂
  linear_combination chord_equation hu + chord_equation hy - chord_equation hv +
    slope x v * h₁ - h₂

/-- The six visible cross directions recover a bounded list containing xu.
The two lines supporting the respective rows are allowed to be parallel. -/
theorem pencil (hp : Rank.Projection.Clean P) (hx : x ∈ P) (hu : u ∈ P)
    (hne : x ≠ u) (hs : Y ⊆ P) (hl : Collinear ℝ (Y : Set ℂ)) (hc : 3 ≤ Y.card)
    (hn : ∀ y ∈ Y, x ≠ y ∧ u ≠ y ∧ slope x y ≠ slope u y)
    (hi : Set.InjOn (slope x) ↑Y) (hj : Set.InjOn (slope u) ↑Y)
    (hw : ∀ y ∈ Y, slope x y ∈ W ∧ slope u y ∈ W) :
    slope x u ∈ allowed (slopeSet P) W := by
  obtain ⟨y,z,v,hy,hz,hv,hyz,hyv,hzv⟩ := two_lt_card_iff.mp hc
  have h₁ := hp.re_ne hx hu hne
  have h₂ (a) (ha : a ∈ Y) := hp.re_ne hx (hs ha) (hn a ha).1
  have h₃ (a) (ha : a ∈ Y) := hp.re_ne hu (hs ha) (hn a ha).2.1
  have h₄ (a) (ha : a ∈ Y) := crossing h₁ (h₂ _ ha) (h₃ _ ha)
  have h₅ := level_line (P:=Y) ⟨hp.sep.mono (coe_subset.mpr hs)⟩ hl hy hz hyz
  apply pencil_mem (observed hx hu hne) (hw y hy).1 (hw z hz).1 (hw v hv).1
    (hw y hy).2 (hw z hz).2 (hw v hv).2
  · exact at_first (hn y hy).2.2 (hi.ne hz hv hzv) (hj.ne hy hz hyz) (hj.ne hy hv hyv)
  exact recover (sub_ne_zero.mpr h₁.symm) (h₄ _ hy) (h₄ _ hz) (h₄ _ hv)
    (determinant (projected (h₂ _ hy) (h₅ _ hy)) (projected (h₂ _ hz) (h₅ _ hz))
      (projected (h₂ _ hv) (h₅ _ hv)))

end Directions.BandGap.Lift.Hidden
