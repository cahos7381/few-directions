/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.AngleGeometric

/-!
# A bound for angular shells with a common centre
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Directions.BandGap.Lift.Angles

open Wiring Rank.Projection
variable {P A X U Y : Finset ℂ} {K n M C B D H L R S T q k m t i j a b : ℕ}
  {x y z u p w : ℂ} {e : ℂ × ℂ}

variable {r R₀ d ρ w₀ : ℝ} {ι : Type*} {J : Finset ι} {W : ι → ℝ} {f : ι → ℕ}

def disk (X : Finset ℂ) (p : ℂ) (d w : ℝ) :=
  X.filter fun x => slope p x ∈ Set.Icc d (d+w)

def ringSet (Y : Finset ℂ) (p : ℂ) (d w : ℝ) :=
  Y.filter fun y => slope p y ∈ Set.Icc (d+w) (d+2*w)

theorem disk_bank : Bank (banker p) X (disk X p d w₀) := by
  refine ⟨filter_subset ..,?_⟩
  intro x hx y hy z hz hxz hzy
  exact mem_filter.mpr ⟨hz,(mem_filter.mp hx).2.1.trans (banker_le hxz),
    (banker_le hzy).trans (mem_filter.mp hy).2.2⟩

theorem shell (hr : 0 < r) (hr' : 0 < ρ) (hR : 2*ρ*R₀ < r) (hw : 0 < w₀)
    (hx : r ≤ p.re-x.re ∧ p.re-x.re ≤ R₀)
    (hy : r ≤ y.re-p.re ∧ y.re-p.re ≤ R₀)
    (hx' : slope p x ∈ Set.Icc d (d+w₀)) (hy' : slope p y ∈ Set.Icc (d+w₀) (d+2*w₀)) :
    d+ρ*w₀ < slope x y ∧ slope x y < d+3*w₀ := by
  have hxp : x.re < p.re := by linarith [hx.1]
  have hpy : p.re < y.re := by linarith [hy.1]
  have hxy := hxp.trans hpy
  have h₁ := chord_equation hxp.ne
  rw [slope_symm] at h₁
  have h₂ := chord_equation hpy.ne
  have h₃ := chord_equation hxy.ne
  constructor
  · apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hxy.le)
    have h₄ := mul_le_mul_of_nonneg_left (show y.re-x.re ≤ 2*R₀ by linarith [hx.2,hy.2])
      (mul_pos hr' hw).le
    have h₅ := mul_lt_mul_of_pos_right hR hw
    have h₆ := mul_le_mul_of_nonneg_right hx'.1 (sub_nonneg.mpr hxp.le)
    have h₇ := mul_le_mul_of_nonneg_right hy'.1 (sub_nonneg.mpr hpy.le)
    have h₈ := mul_le_mul_of_nonneg_left hy.1 hw.le
    linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]
  apply lt_of_mul_lt_mul_right _ (sub_nonneg.mpr hxy.le)
  have h₄ := mul_le_mul_of_nonneg_right hx'.2 (sub_nonneg.mpr hxp.le)
  have h₅ := mul_le_mul_of_nonneg_right hy'.2 (sub_nonneg.mpr hpy.le)
  have h₆ := mul_pos hw (sub_pos.mpr hxp)
  have h₇ := mul_pos hw (sub_pos.mpr hpy)
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

theorem shell_sum (hc : Rank.Projection.Clean P)
    (hr : 0 < r) (hr' : 0 < ρ) (hR : 2*ρ*R₀ < r) (hu : X ⊆ P) (hv : Y ⊆ P)
    (hx : ∀ x ∈ X, r ≤ p.re-x.re ∧ p.re-x.re ≤ R₀)
    (hy : ∀ y ∈ Y, r ≤ y.re-p.re ∧ y.re-p.re ≤ R₀)
    (hw : ∀ i ∈ J, 0 < W i)
    (hg : (J : Set ι).PairwiseDisjoint (fun i => Set.Ioo (d+ρ*W i) (d+3*W i)))
    (hs : ∀ i ∈ J, 2 ≤ (ringSet Y p d (W i)).card ∧
      (ringSet Y p d (W i)).card ≤ (disk X p d (W i)).card)
    (hf : ∀ i ∈ J, (f i)^2 ≤ (disk X p d (W i)).card*(ringSet Y p d (W i)).card) :
    ∑ i ∈ J, f i ≤ 200000000000*(lines P).card+2*X.card := by
  let G := fun i => inside P (d+ρ*W i) (d+3*W i)
  have hgp : (J : Set ι).PairwiseDisjoint G := by
    intro i hi j hj hij
    apply disjoint_left.mpr
    intro t ht ht'
    exact Set.disjoint_left.mp (hg hi hj hij) (mem_filter.mp ht).2 (mem_filter.mp ht').2
  have hcx : Rank.Projection.Clean X := ⟨hc.sep.mono (coe_subset.mpr hu)⟩
  have hcy (i : ι) : Rank.Projection.Clean (ringSet Y p d (W i)) :=
    ⟨hc.sep.mono (coe_subset.mpr ((filter_subset ..).trans hv))⟩
  have hh (i : ι) (hi : i ∈ J) : Cross (disk X p d (W i)) (ringSet Y p d (W i)) (G i) := by
    intro x hx' y hy'
    obtain ⟨hx',hsx⟩ := mem_filter.mp hx'
    obtain ⟨hy',hsy⟩ := mem_filter.mp hy'
    have hxy : x.re < y.re := by linarith [(hx _ hx').1,(hy _ hy').1]
    exact ⟨hxy.ne,mem_filter.mpr ⟨slope_mem (hu hx') (hv hy') hxy,
      shell hr hr' hR (hw i hi) (hx _ hx') (hy _ hy') hsx hsy⟩⟩
  have h := geometric_sum hcx (banker_inj hcx p) (fun i _ => disk_bank)
    (fun i _ => hcy i) hgp (D':=slopeSet P) (fun _ _ => filter_subset ..) hh hs hf
  rw [card_lines]
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ card_image_le) _)

end Directions.BandGap.Lift.Angles
