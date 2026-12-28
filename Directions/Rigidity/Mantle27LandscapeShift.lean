module

public import Directions.Rigidity.Mantle27Quiet

/-!
# The concrete height shift and its angular bound
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle


open Plex Real
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {σ : Measure ℝ} [IsFiniteMeasure σ]
  {s h L B : ℝ} {p q z w : ℂ}
variable {A D f g : ℂ → ℝ} {b : ℝ} {F : ℂ → ℂ} {r : ℕ → ℂ → ℝ}

theorem liftZ_nonreal (s : ℝ) (hh : 0 < h) : (liftZ s h).im ≠ 0 := by
  simpa [liftZ] using hh.ne'

def normalField (F : ℂ → ℂ) (s h : ℝ) (p : ℂ) :=
  (externalAt F (liftZ s h) p - externalAt F s p) / (π*h)

theorem edge_integrable (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hs : BoxData σ s L) (hh : 0 < h) :
    Integrable (Function.uncurry (edgeKernel s h)) (μ.prod μ) := by
  rw [edgeKernel_eye]
  exact eyeKernel_prod hv (slopeKernel_test _ _) (hs.kernel_integrable hh)

theorem edge_interact_le (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hs : BoxData σ s L)
    (hh : 0 < h) (hf : Fraction μ f) (hg : Fraction μ g) :
    interact μ (edgeKernel s h) f g ≤ slopeMean σ s h * ∫ x, f x ∂μ := by
  have hi := edge_integrable hv hs hh
  rw [interact_eq_potential hi hf.box hg.box,← integral_const_mul]
  apply integral_mono_ae (hf.box.integrable_prod (integrable_potential hi hg.box))
    (hf.integrable.const_mul _)
  filter_upwards [hv,hf.nonneg,hi.prod_right_ae] with p hp hx hy
  apply mul_le_mul_of_nonneg_right _ hx
  have he := edgeKernel_value (μ := μ) s h MeasurableSet.univ p
  simp only [potential,mark,indicator_univ,mul_one] at he
  refine le_trans (integral_mono_ae (hg.box.integrable_prod hy) hy ?_) (he.trans_le ?_)
  · filter_upwards [hg.valid] with q hq
    exact mul_le_of_le_one_right (edgeKernel_nonneg hh _ _ _) hq.2
  exact integral_mono_measure hp (ae_of_all _ fun _ => slopeKernel_nonneg hh _) (hs.kernel_integrable hh)

theorem Landscape.shift (hl : Landscape μ A D b B F r)
    (hv : ∀ᵐ p ∂μ, seen μ univ p ≤ σ) (hs : BoxData σ s L) (hh : 0 < h) :
    HeightShift μ (logDistance (project s)) (logDistance (project (liftZ s h)))
      (edgeKernel s h) (externalAt F s) (externalAt F (liftZ s h)) (normalField F s h) (π*h) := by
  refine ⟨edge_integrable hv hs hh,?_,?_,?_⟩
  · have hi := (hl.surface (hl.law.nonreal_log (liftZ_nonreal s hh))).field
    have hj := (hl.surface (hl.law.real_log hv hs)).field
    exact (hi.sub' hj).div_const _
  · filter_upwards [hl.law.real hv hs] with p hp
    exact eq_add_of_sub_eq' (edgeKernel_log hp hh)
  exact ae_of_all _ fun p => by
    rw [normalField,mul_div_cancel₀ _ (by positivity),add_sub_cancel]

theorem normalField_limit {W : Set ℝ} (hF : Quiet F B W)
    (hp : PointLaw μ B) (hs : s ∈ W) :
    Tendsto (fun h => ∫ x, ‖normalField F s h x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨e,he,hv⟩ := hF.error
  have ht := (he.div_const π).mul_const (μ.real univ)
  rw [zero_div,zero_mul] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [hv,self_mem_nhdsWithin] with h hh hh'
  have hh₀ : 0 < h := hh'
  apply norm_integral_le_of_norm_le_const
  filter_upwards [hp.bounded] with x hx
  rw [norm_norm,normalField,norm_div,Real.norm_eq_abs (π*h),abs_of_pos (by positivity)]
  apply (div_le_div_of_nonneg_right (hh.2 s hs h ⟨hh₀,le_rfl⟩ x hx) (by positivity : 0 ≤ π*h)).trans
  exact le_of_eq (by field_simp)

end Directions.Mantle
