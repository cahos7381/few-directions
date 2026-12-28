module

public import Directions.Rigidity.OrchardPair

/-!
# Passing a supporting threshold to all feasible variations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Orchard

open Filter MeasureTheory Set Mantle
open scoped Classical Topology
variable {Q R S : ℕ → Finset ℂ} {μ ν ρ Λ : Measure ℂ}
    {C α B β b c : ℝ} {x v : ℂ} {A D f g : ℂ → ℝ}
    {W Y : Set ℂ} {F : ℂ → ℂ}


open BandGap
variable {Z : ℂ → ℝ}

theorem positive_live (hf : Fraction μ f) : ∀ᵐ x ∂μ, 0<f x → x∈live (partMeasure μ f) := by
  have ha := (ae_withDensity_iff hf.measurable.ennreal_ofReal).mp (live_ae (partMeasure μ f))
  filter_upwards [ha] with x hx hfx using hx (ENNReal.ofReal_pos.mpr hfx).ne'

theorem leftover (ha : Fraction μ A) (hf : Capped μ A b f) :
    Fraction μ (fun x => A x-f x) := by
  refine ⟨ha.measurable.sub hf.fraction.measurable,?_⟩
  filter_upwards [ha.valid,hf.fraction.valid,hf.cap] with x hx hy hz
  exact ⟨sub_nonneg.mpr hz,(sub_le_self _ hy.1).trans hx.2⟩

variable [IsFiniteMeasure μ]

theorem residual (_ha : Fraction μ A) (hf : Capped μ A b f) :
    partMeasure μ (fun x => A x-f x) = partMeasure μ A-partMeasure μ f := by
  have := isFiniteMeasure_of_le _ hf.fraction.part_le
  have he : partMeasure μ (fun x => A x-f x) + partMeasure μ f = partMeasure μ A := by
    unfold partMeasure
    rw [← withDensity_add_right _ hf.fraction.measurable.ennreal_ofReal]
    refine withDensity_congr_ae ?_
    filter_upwards [hf.cap,hf.fraction.nonneg] with x hx hy
    rw [Pi.add_apply,← ENNReal.ofReal_add (sub_nonneg.mpr hx) hy,sub_add_cancel]
  rw [← he,Measure.add_sub_cancel]

theorem threshold_sign (ha : Fraction μ A) (hf : Capped μ A b f)
    (hg : Capped μ A b g)
    (hl : ∀ x∈live (partMeasure μ f), 0≤Z x)
    (hr : ∀ x∈live (partMeasure μ A-partMeasure μ f), Z x≤0) :
    ∀ᵐ x ∂μ, Z x*g x ≤ Z x*f x := by
  rw [← residual ha hf] at hr
  filter_upwards [positive_live hf.fraction,positive_live (leftover ha hf),
    hg.fraction.nonneg,hg.cap] with x hx hy hn hcap
  rcases lt_trichotomy (g x) (f x) with ht|ht|ht
  · exact mul_le_mul_of_nonneg_left ht.le (hl x (hx (lt_of_le_of_lt hn ht)))
  · rw [ht]
  exact mul_le_mul_of_nonpos_left ht.le (hr x (hy (sub_pos.mpr (ht.trans_le hcap))))

theorem threshold_max (ha : Fraction μ A) (hf : Capped μ A b f)
    (hg : Capped μ A b g) (hi : Integrable Z μ)
    (hl : ∀ x∈live (partMeasure μ f), c≤Z x)
    (hr : ∀ x∈live (partMeasure μ A-partMeasure μ f), Z x≤c) :
    (∫ x, Z x*g x ∂μ) ≤ ∫ x, Z x*f x ∂μ := by
  have ht := threshold_sign (Z:=fun x => Z x-c) ha hf hg
    (fun x hx => sub_nonneg.mpr (hl x hx)) (fun x hx => sub_nonpos.mpr (hr x hx))
  have hk := hi.sub (integrable_const c)
  have hu := integral_mono_ae (hg.fraction.box.integrable_prod hk)
    (hf.fraction.box.integrable_prod hk) ht
  simp only [Pi.sub_apply,sub_mul] at hu
  rw [integral_sub (hg.fraction.box.integrable_prod hi) (hg.fraction.integrable.const_mul c),
    integral_sub (hf.fraction.box.integrable_prod hi) (hf.fraction.integrable.const_mul c),
    integral_const_mul,integral_const_mul,hg.mass,hf.mass,sub_le_sub_iff_right] at hu
  exact hu

end Orchard

end Directions
