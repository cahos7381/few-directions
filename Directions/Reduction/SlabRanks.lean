module

public import Directions.Reduction.SlabOptimal

/-!
# Distance energy in increasing quantile coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Slab

open scoped Classical Pointwise
variable {m t x q a b d z : ℝ}

open MeasureTheory
variable {μ ν γ α β : Measure ℝ}
variable {f g : ℝ → ℝ}

abbrev ranks (t : ℝ) : Measure ℝ := volume.restrict (Set.Ioc t 1)

def vote (f : ℝ → ℝ) (u v : ℝ) : ℝ :=
  (Set.Iio u).indicator (fun _ => f u) v - (Set.Ioi u).indicator (fun _ => f u) v

theorem ranks_integrable (hf : Monotone f) (ht : t ≤ 1) :
    Integrable f (ranks t) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hf.intervalIntegrable

theorem vote_integrable (hf : Monotone f) (ht : t ≤ 1) :
    Integrable (Function.uncurry (vote f)) ((ranks t).prod (ranks t)) := by
  have hi := (ranks_integrable hf ht).comp_fst (ranks t)
  exact (hi.indicator (measurableSet_lt measurable_snd measurable_fst)).sub
    (hi.indicator (measurableSet_lt measurable_fst measurable_snd))

theorem vote_row (f : ℝ → ℝ) (hu : x ∈ Set.Ioc t 1) :
    (∫ v, vote f x v ∂ranks t) = (2 * x - 1 - t) * f x := by
  have h₁ : Set.Iio x ∩ Set.Ioc t 1 = Set.Ioo t x := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.le.trans hu.2⟩⟩
  have h₂ : Set.Ioi x ∩ Set.Ioc t 1 = Set.Ioc x 1 := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hu.1.trans h.1, h.2⟩⟩
  unfold vote
  rw [MeasureTheory.integral_sub ((integrable_const _).indicator measurableSet_Iio)
    ((integrable_const _).indicator measurableSet_Ioi),
    integral_indicator_const _ measurableSet_Iio, integral_indicator_const _ measurableSet_Ioi,
    measureReal_restrict_apply measurableSet_Iio, measureReal_restrict_apply measurableSet_Ioi,
    h₁, h₂, Real.volume_real_Ioo, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hu.1.le),
    max_eq_left (sub_nonneg.mpr hu.2), smul_eq_mul, smul_eq_mul]
  ring

theorem vote_pair (hf : Monotone f) (x z : ℝ) :
    |f x - f z| = vote f x z + vote f z x := by
  rcases lt_trichotomy x z with h|h|h
  · simp [vote, Set.indicator, h, not_lt.mpr h.le, abs_of_nonpos (sub_nonpos.mpr (hf h.le))]
    ring
  · subst z
    simp [vote]
  · simp [vote, Set.indicator, h, not_lt.mpr h.le, abs_of_nonneg (sub_nonneg.mpr (hf h.le))]
    ring

theorem ranks_energy (hf : Monotone f) (ht : t ≤ 1) :
    (∫ u, ∫ v, |f u - f v| ∂ranks t ∂ranks t) =
      2 * ∫ u : ℝ in t..1, (2 * u - 1 - t) * f u := by
  have hi := vote_integrable hf ht
  have hj : Integrable (Function.uncurry (fun u v => vote f v u))
      ((ranks t).prod (ranks t)) := hi.swap
  have hx : Integrable (fun u => ∫ v, vote f u v ∂ranks t) (ranks t) := hi.integral_prod_left
  have hy : Integrable (fun u => ∫ v, vote f v u ∂ranks t) (ranks t) := hi.integral_prod_right
  have he : (fun u => ∫ v, |f u - f v| ∂ranks t) =ᵐ[ranks t]
      (fun u => (∫ v, vote f u v ∂ranks t) + ∫ v, vote f v u ∂ranks t) := by
    filter_upwards [hi.prod_right_ae, hj.prod_right_ae] with u h1 h2
    simp_rw [vote_pair hf]
    exact MeasureTheory.integral_add (f := fun v => vote f u v) (g := fun v => vote f v u) h1 h2
  have hr : (fun u => ∫ v, vote f u v ∂ranks t) =ᵐ[ranks t]
      (fun u => (2 * u - 1 - t) * f u) :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hu => vote_row f hu
  rw [integral_congr_ae he, MeasureTheory.integral_add hx hy,
    ← integral_integral_swap hi, integral_congr_ae hr, intervalIntegral.integral_of_le ht, two_mul]

end Slab

end Directions
