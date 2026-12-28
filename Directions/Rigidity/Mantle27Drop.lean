module

public import Directions.Rigidity.Mantle27Support

/-!
# One-sided loss and the first-order cut at a fixed real optimizer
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

omit [IsFiniteMeasure μ] in
theorem interact_mono (hi : Integrable (Function.uncurry K) (μ.prod μ))
    (hk : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2)
    (hf : Fraction μ f) (hg : Fraction μ g) (hw : Fraction μ w) (h : g ≤ᵐ[μ] w) :
    interact μ K f g ≤ interact μ K f w := by
  apply integral_mono_ae (integrable_pair hi hf.box hg.box) (integrable_pair hi hf.box hw.box)
  filter_upwards [hk,Measure.quasiMeasurePreserving_snd.ae h,
    Measure.quasiMeasurePreserving_fst.ae hf.nonneg] with p hp h₁ h₂
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hp) h₂

omit [IsFiniteMeasure μ] in
theorem interact_nonneg (hk : ∀ᵐ p ∂μ.prod μ, 0 ≤ K p.1 p.2)
    (hf : Fraction μ f) (hg : Fraction μ g) : 0 ≤ interact μ K f g := by
  apply integral_nonneg_of_ae
  filter_upwards [hk,Measure.quasiMeasurePreserving_snd.ae hg.nonneg,
    Measure.quasiMeasurePreserving_fst.ae hf.nonneg] with p hp h₁ h₂
  exact mul_nonneg (mul_nonneg hp h₁) h₂

omit [IsFiniteMeasure μ] in
theorem HeightShift.upper (h : HeightShift μ K J Q w v e c)
    (hs : Surface μ K A D w) (hf : Capped μ A b f)
    (hq : ∀ᵐ p ∂μ.prod μ, 0 ≤ Q p.1 p.2) (hc : 0 ≤ c) :
    heightAt μ J A D v f ≤ heightAt μ K A D w f + c * ∫ x, e x*f x ∂μ := by
  rw [h.value hs hf.fraction.box]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hc
  have hu := interact_mono h.kernel hq hf.fraction hf.fraction hs.active hf.cap
  have hl := interact_nonneg hq hf.fraction hs.retained
  unfold heightAt
  linarith only [hu,hl]

omit [IsFiniteMeasure μ] in
theorem HeightShift.surface (h : HeightShift μ K J Q w v e c)
    (hs : Surface μ K A D w) (hj : ∀ x y, J x y = J y x) :
    Surface μ J A D v := by
  refine ⟨?_,hj,hs.active,hs.retained,?_⟩
  · exact (hs.kernel.fun_add (h.kernel.const_mul c)).congr
      (h.changeKernel.mono fun _ hp => hp.symm)
  exact (hs.field.fun_add (h.field.const_mul c)).congr
    (h.changeField.mono fun _ hp => hp.symm)

theorem HeightShift.tangent_loss (h : HeightShift μ K J Q w v e c)
    (hs : Surface μ K A D w) (hj : ∀ x y, J x y = J y x)
    (hf : Capped μ A b f) (hg : Capped μ A b g)
    (hm : ∀ u, Capped μ A b u → heightAt μ K A D w u ≤ heightAt μ K A D w f)
    (hneg : CondNegative μ J) (hc : 0 < c) :
    -tangentAt μ Q A D e f g ≤ (heightAt μ K A D w f-heightAt μ J A D v g)/c := by
  rw [le_div_iff₀ hc]
  have hu := (h.surface hs hj).support hf hg hneg
  rw [h.tangent hs hf.fraction.box hg.fraction.box] at hu
  linarith only [hu,hs.optimal_tangent hf hg hm]

end Directions.Mantle
