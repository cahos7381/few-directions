module

public import Directions.Rigidity.Trace27EntropyIncrement

/-!
# On a zero set the two transverse partials vanish almost everywhere
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Wolff

open Filter Complex
open scoped Topology Classical

variable {u f g : ℂ → ℝ} {z v w : ℂ} {a b c d h r t R M C x y : ℝ}

theorem zero_slope_ae {g g' : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g' t) t) :
    ∀ᵐ t : ℝ, g t = 0 → g' t = 0 := by
  let S := {t | g t = 0 ∧ g' t ≠ 0}
  have hi : ∀ t ∈ S,{t} ∈ 𝓝[S] t := by
    intro t ht
    have he := (hg t).eventually_ne (c := 0) ht.2
    rw [eventually_nhdsWithin_iff] at he
    filter_upwards [mem_nhdsWithin_of_mem_nhds he,self_mem_nhdsWithin] with x hx hxt
    exact by_contra fun h => hx h hxt.1
  obtain ⟨T,_,hc,hs⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun t => {t}) hi
  have hn : S.Countable := hc.mono (by simpa using hs)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hn.measure_zero volume)] with t ht
  exact fun hz => by_contra fun h => ht ⟨hz,h⟩

theorem deriv_real (hu : Differentiable ℝ u) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => u ⟨t,y⟩) (dx u ⟨x,y⟩) x := by
  have he : ∀ t : ℝ, (⟨t,y⟩ : ℂ) = (y : ℂ)*I + 1*t := by
    intro t; apply Complex.ext <;> simp
  simp only [he]
  exact deriv_ray hu _ _ _

theorem deriv_imag (hu : Differentiable ℝ u) (x y : ℝ) :
    HasDerivAt (fun t : ℝ => u ⟨x,t⟩) (dy u ⟨x,y⟩) y := by
  have he : ∀ t : ℝ, (⟨x,t⟩ : ℂ) = (x : ℂ) + I*t := by
    intro t; apply Complex.ext <;> simp
  simp only [he]
  exact deriv_ray hu _ _ _

theorem zero_dy_ae (hu : ContDiff ℝ 1 u) :
    ∀ᵐ z : ℂ, u z = 0 → dy u z = 0 := by
  have ht : ∀ᵐ p : ℝ×ℝ, u ⟨p.1,p.2⟩ = 0 → dy u ⟨p.1,p.2⟩ = 0 := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · exact ae_of_all _ fun x => zero_slope_ae (deriv_imag (hu.differentiable one_ne_zero) x)
    have hi : Measurable (fun p : ℝ × ℝ => (⟨p.1,p.2⟩ : ℂ)) := measurableEquivRealProd.symm.measurable
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun (hu.continuous.measurable.comp hi) measurable_const).compl.union
      (measurableSet_eq_fun ((partial_cont hu I).measurable.comp hi) measurable_const)
  exact volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae ht

theorem zero_dx_ae (hu : ContDiff ℝ 1 u) :
    ∀ᵐ z : ℂ, u z = 0 → dx u z = 0 := by
  have ht : ∀ᵐ p : ℝ×ℝ, u ⟨p.2,p.1⟩ = 0 → dx u ⟨p.2,p.1⟩ = 0 := by
    apply (Measure.ae_prod_iff_ae_ae ?_).mpr
    · exact ae_of_all _ fun y => zero_slope_ae (fun x => deriv_real (hu.differentiable one_ne_zero) x y)
    have hi : Measurable (fun p : ℝ × ℝ => (⟨p.2,p.1⟩ : ℂ)) :=
      measurableEquivRealProd.symm.measurable.comp measurable_swap
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun (hu.continuous.measurable.comp hi) measurable_const).compl.union
      (measurableSet_eq_fun ((partial_cont hu 1).measurable.comp hi) measurable_const)
  have hs := (Measure.measurePreserving_swap (μ := volume (α := ℝ))
    (ν := volume (α := ℝ))).quasiMeasurePreserving.ae ht
  exact volume_preserving_equiv_real_prod.quasiMeasurePreserving.ae hs

theorem zero_mixed_ae (hu : ContDiff ℝ 2 u) :
    ∀ᵐ z : ℂ, dx u z * dy u z = 0 → dy (dx u) z = 0 := by
  filter_upwards [zero_dy_ae (partial_c1 hu 1),zero_dx_ae (partial_c1 hu I)] with z hx hy
  intro h
  rcases mul_eq_zero.mp h with h | h
  · exact hx h
  exact (mixed_commute hu z).trans (hy h)

end Wolff
end Directions
