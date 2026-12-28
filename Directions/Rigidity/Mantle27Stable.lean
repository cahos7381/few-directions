module

public import Directions.Rigidity.Mantle27Landscape

/-!
# Uniform variation of a constrained objective
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {u : X → ℂ} {d : X → ℝ}
variable {f g A D w : X → ℝ} {K : X → X → ℝ} {S : Set ℂ} {b : ℝ}

variable {J : X → X → ℝ} {v : X → ℝ} {e : ℝ}

omit [IsFiniteMeasure μ] in
theorem pair_norm_bound (hf : Box μ f) (hg : Box μ g) {e : X × X → ℝ}
    (he : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2-J p.1 p.2‖ ≤ e p) :
    ∀ᵐ p ∂μ.prod μ, ‖pair K f g p-pair J f g p‖ ≤ e p := by
  filter_upwards [he,Measure.quasiMeasurePreserving_fst.ae hf.bound,
    Measure.quasiMeasurePreserving_snd.ae hg.bound] with p hp h₁ h₂
  simp only [pair,← sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (by positivity) h₁).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h₂).trans hp)

theorem interact_stable (hf : Box μ f) (hg : Box μ g)
    (hi : Integrable (Function.uncurry K) (μ.prod μ))
    (hj : Integrable (Function.uncurry J) (μ.prod μ))
    (he : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2-J p.1 p.2‖ ≤ e) :
    ‖interact μ K f g - interact μ J f g‖ ≤ e*(μ.prod μ).real univ := by
  rw [interact,interact,← integral_sub (integrable_pair hi hf hg) (integrable_pair hj hf hg)]
  exact norm_integral_le_of_norm_le_const (pair_norm_bound hf hg he)

theorem field_stable (hf : Box μ f) (hi : Integrable w μ) (hj : Integrable v μ)
    (he : ∀ᵐ x ∂μ, ‖w x-v x‖ ≤ e) :
    ‖(∫ x, w x*f x ∂μ) - ∫ x, v x*f x ∂μ‖ ≤ e*μ.real univ := by
  rw [← integral_sub (hf.integrable_prod hi) (hf.integrable_prod hj)]
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hf.bound,he] with x hx he'
  rw [← sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans he'

def variationMass (μ : Measure X) := 3*(μ.prod μ).real univ + μ.real univ

theorem Surface.stable (hi : Surface μ K A D w) (hj : Surface μ J A D v)
    (hf : Fraction μ f) (he : ∀ᵐ p ∂μ.prod μ, ‖K p.1 p.2-J p.1 p.2‖ ≤ e)
    (he' : ∀ᵐ x ∂μ, ‖w x-v x‖ ≤ e) :
    ‖heightAt μ K A D w f-heightAt μ J A D v f‖ ≤ e*variationMass μ := by
  have ha := interact_stable hf.box hi.active.box hi.kernel hj.kernel he
  have hd := interact_stable hf.box hi.retained.box hi.kernel hj.kernel he
  have h₀ := interact_stable hf.box hf.box hi.kernel hj.kernel he
  have h₁ := field_stable hf.box hi.field hj.field he'
  simp only [heightAt,variationMass,Real.norm_eq_abs,abs_le] at *
  constructor <;> linarith only [ha.1,ha.2,hd.1,hd.2,h₀.1,h₀.2,h₁.1,h₁.2]

end Directions.Mantle
