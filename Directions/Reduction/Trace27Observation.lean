module

public import Directions.Reduction.Trace27Round

/-!
# A single observer controls the angle and the variation of internal slopes
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {Λ : Measure ℝ}
variable {s b h D K l : ℝ} {X Y : Set ℝ} {p q r : ℝ × ℝ}

def slopeOf (r p : ℝ × ℝ) : ℝ := (p.2-r.2)/(p.1-r.1)

def observed (r : ℝ × ℝ) (W : Set ℝ) :=
  {p : ℝ × ℝ | p.1 ≠ r.1 ∧ slopeOf r p ∈ W}

def controlsAt (ρ : Measure (ℝ × ℝ)) (Λ : Measure ℝ) (r : ℝ × ℝ) : Prop :=
  ∀ W : Set ℝ, MeasurableSet W → ρ.real (observed r W) ≤ Λ.real W

def ObservationBound (ρ : Measure (ℝ × ℝ)) (Λ : Measure ℝ) : Prop :=
  ∀ᵐ r ∂ρ, controlsAt ρ Λ r

theorem ObservationBound.exists_in (ho : ObservationBound ρ Λ) {S : Set (ℝ × ℝ)}
    (hp : 0 < ρ.real S) : ∃ r ∈ S, controlsAt ρ Λ r := by
  by_contra! hn
  have ht : ρ S = 0 := measure_mono_null (fun r hr => hn r hr) (ae_iff.mp ho)
  simp [Measure.real, ht] at hp

theorem slopeOf_sub (hpr : p.1 ≠ r.1) (s : ℝ) :
    slopeOf r p - s = (intercept s p - intercept s r) / (p.1-r.1) := by
  unfold slopeOf intercept
  field_simp [sub_ne_zero.mpr hpr]
  ring

theorem observer_band (hh : 0 < h) (hk : 0 < K) (hg : gapAcross (2/K) X Y)
    (hp : p ∈ band s b h X) (hr : r ∈ band s b h Y) :
    p.1 ≠ r.1 ∧ |slopeOf r p - s| ≤ K*h := by
  have hf := (show 0 < 2/K by positivity).trans_le (hg _ hp.1 _ hr.1)
  have hn : p.1 ≠ r.1 := sub_ne_zero.mp (abs_pos.mp hf)
  refine ⟨hn, ?_⟩
  rw [slopeOf_sub hn, abs_div, div_le_iff₀ hf]
  exact cross_band hh hk hg (show (p,r) ∈ _ from ⟨hp,hr⟩)

theorem observer_variation (hh : 0 < h) (hk : 0 < K) (hd : 0 < D)
    (hg : gapAcross (2/K) X Y) (hdia : ∀ x ∈ X, ∀ y ∈ X, |x-y| ≤ D)
    (hp : p ∈ band s b h X) (hr : r ∈ band s b h Y) (hq : q ∈ band s b h X)
    (hpq : (p,q) ∈ stripDirections s (K*h)) :
    q ∈ observed r (Ioc (slopeOf r p - 2*K^2*D*h) (slopeOf r p + 2*K^2*D*h)) := by
  obtain ⟨hn,hg'⟩ := observer_band hh hk hg hp hr
  obtain ⟨hm,_⟩ := observer_band hh hk hg hq hr
  have hq' := hg _ hq.1 _ hr.1
  have hf := (show 0 < 2/K by positivity).trans_le hq'
  have he :
      (slopeOf r q - slopeOf r p) * (q.1-r.1) =
        (intercept s q - intercept s p) - (slopeOf r p - s)*(q.1-p.1) := by
    unfold slopeOf intercept
    field_simp [sub_ne_zero.mpr hm, sub_ne_zero.mpr hn]
    ring
  have ht : |slopeOf r q - slopeOf r p| * |q.1-r.1| ≤
      K*h*D + K*h*D := by
    rw [← abs_mul, he]
    apply le_trans (abs_sub _ _)
    apply add_le_add
    · rw [abs_sub_comm]
      exact le_trans hpq (mul_le_mul_of_nonneg_left (hdia _ hp.1 _ hq.1) (by positivity))
    · rw [abs_mul]
      exact mul_le_mul hg' (hdia _ hq.1 _ hp.1) (abs_nonneg _) (by positivity)
  have hu : |slopeOf r q - slopeOf r p| < 2*K^2*D*h := by
    apply lt_of_mul_lt_mul_right _ hf.le
    apply ht.trans_lt
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hq'
      (show 0 ≤ 2*K^2*D*h by positivity))
    field_simp
    linarith
  exact ⟨hm, by linarith only [(abs_lt.mp hu).1], by linarith only [(abs_lt.mp hu).2]⟩

end Trace
end Directions
