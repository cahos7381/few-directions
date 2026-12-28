module

public import Directions.Rigidity.Mantle27Surface

/-!
# Supporting planes and an exact shift formula
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {A D f g w : X → ℝ} {b : ℝ} {z : ℕ → X → ℝ}
  {K J Q : X → X → ℝ}

variable {v e : X → ℝ} {c : ℝ}

theorem Surface.optimal_tangent (hs : Surface μ K A D w)
    (hf : Capped μ A b f) (hg : Capped μ A b g)
    (hm : ∀ u, Capped μ A b u → heightAt μ K A D w u ≤ heightAt μ K A D w f) :
    tangentAt μ K A D w f g ≤ heightAt μ K A D w f := by
  apply sub_nonpos.mp
  apply quadratic_slope (q := interact μ K (fun x => g x-f x) (fun x => g x-f x))
    (r := heightAt μ K A D w f)
  intro t ht
  rw [← hs.expand hf.fraction hg.fraction]
  exact hm _ (hf.segment hg ht)

theorem Surface.support (hs : Surface μ K A D w)
    (hf : Capped μ A b f) (hg : Capped μ A b g) (hc : CondNegative μ K) :
    heightAt μ K A D w g ≤ tangentAt μ K A D w f g := by
  have h₀ : (∫ x, g x-f x ∂μ) = 0 := by
    rw [integral_sub hg.fraction.integrable hf.fraction.integrable,hg.mass,hf.mass,sub_self]
  have he : (fun x => f x + 1*(g x-f x)) = g := by ext; ring
  have hh := hs.expand hf.fraction hg.fraction 1
  rw [he] at hh
  linarith only [hh,hc _ (hf.fraction.diff hg.fraction) h₀]

omit [IsFiniteMeasure μ] in
theorem interact_shift (hk : Integrable (Function.uncurry K) (μ.prod μ))
    (hq : Integrable (Function.uncurry Q) (μ.prod μ))
    (he : ∀ᵐ p ∂μ.prod μ, J p.1 p.2 = K p.1 p.2 + c*Q p.1 p.2)
    (hf : Box μ f) (hg : Box μ g) :
    interact μ J f g = interact μ K f g + c*interact μ Q f g := by
  unfold interact
  rw [← integral_const_mul,← integral_add (integrable_pair hk hf hg)
    ((integrable_pair hq hf hg).const_mul c)]
  apply integral_congr_ae
  filter_upwards [he] with p hp
  unfold pair
  rw [hp]
  ring

omit [IsFiniteMeasure μ] in
theorem field_shift (hw : Integrable w μ) (he : Integrable e μ)
    (hv : ∀ᵐ x ∂μ, v x = w x+c*e x) (hf : Box μ f) :
    (∫ x, v x*f x ∂μ) = (∫ x, w x*f x ∂μ) + c*∫ x, e x*f x ∂μ := by
  rw [← integral_const_mul,← integral_add (hf.integrable_prod hw)
    ((hf.integrable_prod he).const_mul c)]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx]
  ring

structure HeightShift (μ : Measure X) (K J Q : X → X → ℝ) (w v e : X → ℝ) (c : ℝ) : Prop where
  kernel : Integrable (Function.uncurry Q) (μ.prod μ)
  field : Integrable e μ
  changeKernel : ∀ᵐ p ∂μ.prod μ, J p.1 p.2 = K p.1 p.2 + c*Q p.1 p.2
  changeField : ∀ᵐ x ∂μ, v x = w x+c*e x

omit [IsFiniteMeasure μ] in
theorem HeightShift.tangent (h : HeightShift μ K J Q w v e c)
    (hs : Surface μ K A D w) (hf : Box μ f) (hg : Box μ g) :
    tangentAt μ J A D v f g = tangentAt μ K A D w f g + c*tangentAt μ Q A D e f g := by
  unfold tangentAt
  rw [interact_shift hs.kernel h.kernel h.changeKernel hg hf,
    interact_shift hs.kernel h.kernel h.changeKernel hf hf,
    interact_shift hs.kernel h.kernel h.changeKernel hg hs.active.box,
    interact_shift hs.kernel h.kernel h.changeKernel hg hs.retained.box,
    field_shift hs.field h.field h.changeField hg]
  ring

omit [IsFiniteMeasure μ] in
theorem HeightShift.value (h : HeightShift μ K J Q w v e c)
    (hs : Surface μ K A D w) (hf : Box μ f) :
    heightAt μ J A D v f = heightAt μ K A D w f + c*heightAt μ Q A D e f := by
  unfold heightAt
  rw [interact_shift hs.kernel h.kernel h.changeKernel hf hf,
    interact_shift hs.kernel h.kernel h.changeKernel hf hs.active.box,
    interact_shift hs.kernel h.kernel h.changeKernel hf hs.retained.box,
    field_shift hs.field h.field h.changeField hf]
  ring

end Directions.Mantle
