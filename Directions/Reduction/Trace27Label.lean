module

public import Directions.Reduction.Trace27SampleLaw

/-!
# Choosing narrow squares with uniform labels and negligible deletion
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace Chord

open Filter
open scoped Topology

variable {Λ : Measure ℝ} {L : ℝ → ℝ} {G H : Set ℝ} {s l ε : ℝ}

def LabelPoint (Λ : Measure ℝ) (G : Set ℝ) (L : ℝ → ℝ) (s l : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ H : Set ℝ, MeasurableSet H ∧ H ⊆ G ∧
    (∀ u ∈ H, |L u-l| ≤ ε) ∧ DensityAt (Λ.restrict Hᶜ) s 0

def precision (j : ℕ) : ℝ := 1 / (j + (1:ℝ))

theorem precision_pos (j : ℕ) : 0 < precision j := by unfold precision; positivity

theorem precision_le (j : ℕ) : precision j ≤ 1 := by
  unfold precision
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) j])

theorem precision_limit : Tendsto precision atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def GoodWindow (G : Set ℝ) (L : ℝ → ℝ) (s l ε h : ℝ) (E : Set ℝ) : Prop :=
  ∀ z ∈ accepted s h E, z ∈ admissible G ∧ |L z.1-l| ≤ ε

theorem LabelPoint.step [IsFiniteMeasure Λ] (hl : LabelPoint Λ G L s l)
    (he : 0 < ε) :
    ∃ h : ℝ, ∃ E : Set ℝ, 0 < h ∧ h ≤ ε ∧ MeasurableSet E ∧
      Λ.real E / (2*h) ≤ ε ∧ GoodWindow G L s l ε h E := by
  obtain ⟨H,hm,hi,hu,hd⟩ := hl ε he
  have ht := density_center hd (show (0:ℝ) < 1 by norm_num)
  rw [mul_zero] at ht
  obtain ⟨h,hb,hc,hp⟩ := (((ht.eventually (eventually_le_nhds he)).and
    (((eventually_le_nhds he).filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin))).exists
  refine ⟨h,Ioc (s-h) (s+h) ∩ Hᶜ,hp,hc,measurableSet_Ioc.inter hm.compl,?_,?_⟩
  · change densityWindow _ _ _ _ ≤ ε at hb
    rw [densityWindow,one_mul,measureReal_restrict_apply measurableSet_Ioc] at hb
    exact hb
  · intro z hz
    have hz' : z.1 ∈ H := by
      by_contra hn
      exact hz.2 ⟨⟨hz.1.1.1,hz.1.1.2.le⟩,hn⟩
    exact ⟨hi hz',hu _ hz'⟩

theorem LabelPoint.choose [IsFiniteMeasure Λ] (hl : LabelPoint Λ G L s l) :
    ∃ (r : ℕ → ℝ) (A : ℕ → Set ℝ), Negligible Λ r A ∧ (∀ j, 0 < r j) ∧
      ∀ j, GoodWindow G L s l (precision j) (r j) (A j) := by
  choose r A hp hh hm hd hw using fun j => hl.step (precision_pos j)
  refine ⟨r,A,⟨?_,hm,?_⟩,hp,hw⟩
  · rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds precision_limit
      (fun j => (hp j).le) hh,Eventually.of_forall hp⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds precision_limit
      (fun j => div_nonneg measureReal_nonneg (mul_pos (by norm_num) (hp j)).le) hd

end Chord

end Trace
end Directions
