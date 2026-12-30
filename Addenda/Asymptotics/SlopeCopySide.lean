module

public import Addenda.Asymptotics.SlopeCopyHoles

/-!
# The labelled slope order determines which points are on the same horizontal side
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Copy

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid
open Real (pi)
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ} {a b d r : ℝ}
    {n m i j k l N : ℕ} {F L : PlaneMap} {ι : Type}
    {f h : ι → ℝ} {p q e : ι → ℂ}


theorem side_read (hne : x.re≠y.re) (hn : level d x≠level d y) :
    (x.re<y.re ↔ d<Directions.slope x y) ↔ level d x<level d y := by
  rcases lt_or_gt_of_ne hne with h|h
  · simp only [h,true_iff,(level_lt_right h).1]
  rw [slope_symm,(level_lt_right h).1.symm]
  rcases lt_or_gt_of_ne hn with h'|h'
  · simp only [h'.not_gt,h.not_gt,h',iff_self]
  simp only [h',h'.not_gt,h.not_gt,iff_true]

theorem side (hP : Regular P) (hx : x∈P) (hy : y∈P) (hz : z∈P)
    (hxy : x≠y) (hxz : x≠z) (hyz : y≠z) :
    (x.re<y.re ↔ x.re<z.re) ↔
    (Directions.slope y z<Directions.slope x y ↔ Directions.slope y z<Directions.slope x z) := by
  have he : Edge P (tick P y z) y z := ⟨hy,hz,hyz,rfl⟩
  have h₁ := hP.equal_level he
  have h₂ := hP.apart he hx hxy hxz
  rw [he.tilt_eq] at h₁ h₂
  have h₃ := side_read (hP.re_ne hx hy hxy) h₂
  have h₄ := side_read (hP.re_ne hx hz hxz) (h₁ ▸ h₂ : level (Directions.slope y z) x≠level (Directions.slope y z) z)
  rw [←h₁] at h₄
  tauto

def agrees (G : ℂ → ℂ) (x y : ℂ) := x.re<y.re ↔ (G x).re<(G y).re

variable {G : ℂ → ℂ} {D : ℝ → ℝ} (o : Drawing P G D)
include o

theorem Drawing.ne (hx : x∈P) (hy : y∈P) (hxy : x≠y) : G x≠G y :=
  fun he => hxy (o.inj hx hy he)

theorem Drawing.same_side (hx : x∈P) (hy : y∈P) (hz : z∈P)
    (hxy : x≠y) (hxz : x≠z) : agrees G x y ↔ agrees G x z := by
  by_cases he : y=z
  · rw [he]
  have h₁ := side o.old hx hy hz hxy hxz he
  have h₂ := side o.new (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    (mem_image_of_mem _ hz) (o.ne hx hy hxy) (o.ne hx hz hxz) (o.ne hy hz he)
  rw [o.slope_lt hy hz he hx hy hxy,o.slope_lt hy hz he hx hz hxz,←h₁] at h₂
  unfold agrees
  clear h₁
  tauto

end Turn.Copy

end Directions
