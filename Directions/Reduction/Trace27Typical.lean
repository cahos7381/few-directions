module

public import Directions.Reduction.Trace27Tiny

/-!
# Coherence of the rational window derivatives at a normal parameter
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {π : ℝ × ℝ → ℝ} {X Y : Set ℝ} {s R : ℝ}

def rate (ρ : Measure (ℝ × ℝ)) (π : ℝ × ℝ → ℝ) (s : ℝ) (X : Set ℝ) :=
  lineDensity (push ρ π X) s

def cuts (ρ : Measure (ℝ × ℝ)) (π : ℝ × ℝ → ℝ) (s : ℝ) (q : ℚ) :=
  rate ρ π s (Iic (q:ℝ))

def Normal (ρ : Measure (ℝ × ℝ)) (π : ℝ × ℝ → ℝ) (s : ℝ) :=
  ∀ X : Set ℝ, Horizon X → DensityAt (push ρ π X) s (rate ρ π s X)

theorem normal_ae (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (π : ℝ × ℝ → ℝ) :
    ∀ᵐ s : ℝ, Normal ρ π s := by
  have : Countable {X | Horizon X} := horizon_countable.to_subtype
  have h := ae_all_iff.mpr fun X : {X | Horizon X} => lineDensity_ae (push ρ π X.val)
  exact h.mono fun _ hx X hm => hx ⟨X,hm⟩

theorem rate_nn (ρ : Measure (ℝ × ℝ)) (π : ℝ × ℝ → ℝ) (s : ℝ) (X : Set ℝ) :
    0 ≤ rate ρ π s X := ENNReal.toReal_nonneg

theorem lower_mask (q : ℚ) : Horizon (Iic (q:ℝ)) := Or.inr (Or.inr (Or.inl ⟨q,rfl⟩))

theorem middle_mask (q r : ℚ) : Horizon (Ioc (q:ℝ) r) := Or.inr (Or.inl ⟨q,r,rfl⟩)

theorem Normal.order [IsFiniteMeasure ρ] (hn : Normal ρ π s) (hp : Measurable π)
    (hx : Horizon X) (hy : Horizon Y) (hi : X ⊆ Y) :
    rate ρ π s X ≤ rate ρ π s Y := by
  have hl := density_center (hn X hx) (show (0:ℝ) < 1 by norm_num)
  have hr := density_center (hn Y hy) (show (0:ℝ) < 1 by norm_num)
  rw [one_mul] at hl hr
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [eventually_mem_nhdsWithin] with h hh
  change 0 < h at hh
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (measure_lt_top _ _).ne (push_mono ρ hp hi _)) (by positivity)

theorem Normal.add [IsFiniteMeasure ρ] (hn : Normal ρ π s) (hp : Measurable π)
    (hx : Horizon X) (hy : Horizon Y) (hd : Disjoint X Y) (hu : Horizon (X ∪ Y)) :
    rate ρ π s (X ∪ Y) = rate ρ π s X + rate ρ π s Y := by
  have he : lineCDF (push ρ π (X ∪ Y)) = lineCDF (push ρ π X) + lineCDF (push ρ π Y) := by
    funext t
    rw [push_add ρ hp hd hy.meas,lineCDF_add]
    rfl
  have hh := hn _ hu
  rw [DensityAt,he] at hh
  exact hh.unique ((hn X hx).add (hn Y hy))

theorem Normal.split [IsFiniteMeasure ρ] (hn : Normal ρ π s) (hp : Measurable π)
    {q r : ℚ} (h : q ≤ r) :
    cuts ρ π s r = cuts ρ π s q + rate ρ π s (Ioc (q:ℝ) r) := by
  have he : Iic (q:ℝ) ∪ Ioc (q:ℝ) r = Iic (r:ℝ) := by
    ext x
    constructor
    · rintro (hx|hx)
      · exact (show x ≤ (q:ℝ) from hx).trans (by exact_mod_cast h)
      · exact hx.2
    · intro hx
      rcases le_or_gt x (q:ℝ) with ht|ht
      · exact Or.inl ht
      · exact Or.inr ⟨ht,hx⟩
  have hu : Horizon (Iic (q:ℝ) ∪ Ioc (q:ℝ) r) := he.symm ▸ lower_mask r
  have hd : Disjoint (Iic (q:ℝ)) (Ioc (q:ℝ) r) :=
    disjoint_left.mpr fun _ h₁ h₂ => not_lt.mpr h₁ h₂.1
  have hv := hn.add hp (lower_mask q) (middle_mask q r) hd hu
  rw [he] at hv
  exact hv

theorem Normal.zero [IsFiniteMeasure ρ] (hn : Normal ρ π s)
    (hp : Measurable π) (hx : Horizon X) (hz : ρ (Prod.fst ⁻¹' X) = 0) :
    rate ρ π s X = 0 := by
  have he := Measure.measure_univ_eq_zero.mp ((push_total ρ hp X).trans hz)
  have h := hn X hx
  rw [DensityAt,he] at h
  have ht : lineCDF 0 = fun _ => 0 := by ext x; simp [lineCDF]
  rw [ht] at h
  exact h.unique (hasDerivAt_const _ _)

theorem Normal.full [IsFiniteMeasure ρ] (hn : Normal ρ π s)
    (hx : Horizon X) (hz : ∀ᵐ p ∂ρ, p.1 ∈ X) : rate ρ π s X = rate ρ π s univ := by
  have he : push ρ π X = push ρ π univ := by
    unfold push
    rw [preimage_univ, Measure.restrict_univ]
    have hu : (Prod.fst ⁻¹' X : Set (ℝ × ℝ)) =ᵐ[ρ] univ := by
      filter_upwards [hz] with p hp
      exact iff_true_intro hp
    rw [Measure.restrict_congr_set hu,Measure.restrict_univ]
  have ht := hn X hx
  rw [DensityAt,he] at ht
  exact ht.unique (hn univ (Or.inl rfl))

end CutKernel

end Trace
end Directions
