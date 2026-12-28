module

public import Directions.Rotation.Kinetic27Subdivision

/-!
# Removal of the pivot and all real horizontal distribution functions
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Kinetic

open Slab Trace Filter
open scoped Topology


variable {ρ : Measure Plane} [IsFiniteMeasure ρ] {s d a C R ε : ℝ}
    {b : ℝ → ℝ} {X : Set ℝ}

theorem compares_split {r ε₁ ε₂ : ℝ} (hx : MeasurableSet X)
    (hl : Compares (vertical ρ s a (X ∩ Iic r)) C ε₁)
    (hr : Compares (vertical ρ s a (X ∩ Ioi r)) C ε₂) :
    Compares (vertical ρ s a X) C (ε₁+ε₂) := by
  rw [show vertical ρ s a X = _ from funext (vertical_split ρ s a hx r)]
  exact hl.add hr

theorem ThinWindows.vertical (ht : ThinWindows ρ s a) (x : ℝ) (he : 0 < ε) :
    ∃ u v : ℚ, (u:ℝ) < x ∧ x < v ∧
      ∀ᶠ h in 𝓝[≠] (0:ℝ), vertical ρ s a (Ioc (u:ℝ) v) h ≤ ε := by
  obtain ⟨u,v,hu,hv,h⟩ := ht x _ (half_pos he)
  refine ⟨u,v,hu,hv,?_⟩
  filter_upwards [tendsto_abs_nhdsNE_zero.eventually h,eventually_mem_nhdsWithin]
    with y hy hn
  exact (along_le_band measurableSet_Ioc hn).trans (by linarith only [hy])

theorem compares_small {u v : ℚ} (hc : 0 ≤ C)
    (h : ∀ᶠ h in 𝓝[≠] (0:ℝ), vertical ρ s a (Ioc (u:ℝ) v) h ≤ ε)
    (hx : X ⊆ Ioc (u:ℝ) v) : Compares (vertical ρ s a X) C ε := by
  unfold Compares
  filter_upwards [h.prod_inl _] with p hp
  exact ((vertical_mono ρ s a hx _).trans hp).trans
    (le_add_of_nonneg_left (mul_nonneg hc (vertical_pos _ _ _ _ _)))

theorem horizon_relative (hd : HasDerivAt b d s) (ha : RowDerivatives ρ b s)
    (hp : HorizontalBound ρ R) (ht : ThinWindows ρ s (b s)) (hx : Horizon X)
    (hc : 1 < C) : Relative (vertical ρ s (b s) X) C := by
  intro ε he
  obtain ⟨u,v,hu,hv,h⟩ := ht.vertical (-d) (show 0 < ε/3 by positivity)
  rw [show ε = ε/3 + (ε/3 + ε/3) by ring]
  refine compares_split (r := (u:ℝ)) hx.meas ?_
    (compares_split (r := (v:ℝ)) (hx.upper u).meas ?_ ?_)
  · refine away_relative hd ha hp (hx.lower u) hc (sub_pos.mpr hu) ?_ _ (by positivity)
    intro x h
    exact le_trans (by linarith only [mem_Iic.mp h.2] : _ ≤ -(x+d)) (neg_le_abs _)
  · exact compares_small (by linarith only [hc]) h (fun _ h => ⟨h.1.2,h.2⟩)
  refine away_relative hd ha hp ((hx.upper u).upper v) hc (sub_pos.mpr hv) ?_ _ (by positivity)
  intro x h
  exact le_trans (by linarith only [mem_Ioi.mp h.2] : _ ≤ x+d) (le_abs_self _)

theorem cdf_relative (hd : HasDerivAt b d s) (ha : RowDerivatives ρ b s)
    (hp : HorizontalBound ρ R) (ht : ThinWindows ρ s (b s)) (x : ℝ)
    (hc : 1 < C) : Relative (vertical ρ s (b s) (Iic x)) C := by
  intro ε he
  obtain ⟨u,v,hu,hv,h⟩ := ht.vertical x (half_pos he)
  rw [← add_halves ε]
  refine compares_split (r := (u:ℝ)) measurableSet_Iic ?_
    (compares_small (by linarith only [hc]) h (fun _ h => ⟨h.2,(mem_Iic.mp h.1).trans hv.le⟩))
  rw [inter_eq_self_of_subset_right (Iic_subset_Iic.mpr hu.le)]
  exact horizon_relative hd ha hp ht (.inr (.inr (.inl ⟨u,rfl⟩))) hc _ (half_pos he)

end Directions.Kinetic
