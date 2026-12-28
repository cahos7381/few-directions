module

public import Directions.Rigidity.OrchardSupport

/-!
# Linear and quadratic terms on a capped surface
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

variable [IsFiniteMeasure μ] {K : ℂ → ℂ → ℝ} {w : ℂ → ℝ} {k : ℝ}

def variation (μ : Measure ℂ) (K : ℂ → ℂ → ℝ) (A D w f : ℂ → ℝ) (k : ℝ) (x : ℂ) :=
  k*potential μ K f x - potential μ K A x - potential μ K D x + w x

theorem integrable_variation (hs : Surface μ K A D w) (hf : Fraction μ f) (k : ℝ) :
    Integrable (variation μ K A D w f k) μ :=
  ((((integrable_potential hs.kernel hf.box).const_mul k).sub
    (integrable_potential hs.kernel hs.active.box)).sub
      (integrable_potential hs.kernel hs.retained.box)).add hs.field

theorem variation_eq (hs : Surface μ K A D w) (hf : Fraction μ f)
    (hg : Fraction μ g) (k : ℝ) :
    (∫ x, variation μ K A D w f k x * g x ∂μ) =
      k*interact μ K g f-interact μ K g A-interact μ K g D+∫ x,w x*g x ∂μ := by
  have hf' := (hg.box.integrable_prod (integrable_potential hs.kernel hf.box)).const_mul k
  have ha := hg.box.integrable_prod (integrable_potential hs.kernel hs.active.box)
  have hd := hg.box.integrable_prod (integrable_potential hs.kernel hs.retained.box)
  have hw := hg.box.integrable_prod hs.field
  simp only [variation,add_mul,sub_mul,mul_assoc k]
  rw [integral_add ((hf'.sub' ha).sub' hd) hw,integral_sub (hf'.sub' ha) hd,
    integral_sub hf' ha,integral_const_mul,interact_eq_potential hs.kernel hg.box hf.box,
    interact_eq_potential hs.kernel hg.box hs.active.box,
    interact_eq_potential hs.kernel hg.box hs.retained.box]

theorem variation_height (hs : Surface μ K A D w) (hf : Fraction μ f) :
    (∫ x, variation μ K A D w f 1 x * f x ∂μ) = heightAt μ K A D w f := by
  rw [variation_eq hs hf hf,one_mul]
  rfl

theorem variation_tangent (hs : Surface μ K A D w) (hf : Fraction μ f)
    (hg : Fraction μ g) :
    (∫ x, variation μ K A D w f 2 x * g x ∂μ) =
      tangentAt μ K A D w f g + interact μ K f f := by
  rw [variation_eq hs hf hg,tangentAt]
  ring

theorem tangent_self (μ : Measure ℂ) (K : ℂ → ℂ → ℝ) (A D w f : ℂ → ℝ) :
    tangentAt μ K A D w f f = heightAt μ K A D w f := by
  unfold tangentAt heightAt
  ring

theorem supports_best (hs : Surface μ K A D w) (hf : Capped μ A b f)
    (hn : CondNegative μ K)
    (hl : ∀ x∈BandGap.live (partMeasure μ f), c ≤ variation μ K A D w f 2 x)
    (hr : ∀ x∈BandGap.live (partMeasure μ A-partMeasure μ f),
      variation μ K A D w f 2 x ≤ c) :
    heightAt μ K A D w f = bestValue μ K A D w b := by
  obtain ⟨g,hg,he⟩ := hs.attains ⟨f,hf⟩
  apply le_antisymm (hs.best_le hf)
  have ht := threshold_max hs.active hf hg (integrable_variation hs hf.fraction 2) hl hr
  rw [variation_tangent hs hf.fraction hg.fraction,variation_tangent hs hf.fraction hf.fraction,
    tangent_self] at ht
  have hq := hn _ (hf.fraction.diff hg.fraction) (by
    rw [integral_sub hg.fraction.integrable hf.fraction.integrable,hg.mass,hf.mass,sub_self])
  have hu := hs.expand hf.fraction hg.fraction 1
  simp only [one_mul,one_pow,add_sub_cancel] at hu
  linarith only [ht,hu,hq,he]

end Orchard

end Directions
