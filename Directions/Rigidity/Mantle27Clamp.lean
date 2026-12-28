module

public import Directions.Rigidity.Mantle27RowLog

/-!
# A globally continuous version of each locally holomorphic field
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

open Plex
variable {μ : Measure ℂ} [IsFiniteMeasure μ] {A D S T : Set ℂ} {s b L : ℝ}
  {f g : ℂ → ℝ} {u v : ℝ → ℝ} {F : ℂ → ℂ}
variable {R : ℝ} {p : Polynomial ℝ} {ν ω : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ω]

open scoped ComplexConjugate
variable {B K H : ℝ} {V : Set ℝ}

def diskClamp (H : ℝ) (z : ℂ) := (H / max H ‖z‖) • z

theorem diskClamp_continuous (hh : 0 < H) : Continuous (diskClamp H) := by
  unfold diskClamp
  fun_prop (disch := intro x; exact (hh.trans_le (le_max_left _ _)).ne')

theorem diskClamp_id (hh : 0 < H) {z : ℂ} (hz : ‖z‖ ≤ H) : diskClamp H z = z := by
  rw [diskClamp,max_eq_left hz,div_self hh.ne',one_smul]

theorem diskClamp_bound (hh : 0 < H) (z : ℂ) : ‖diskClamp H z‖ ≤ H := by
  have hx := hh.trans_le (le_max_left H ‖z‖)
  rw [diskClamp,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hh hx),
    div_mul_eq_mul_div,div_le_iff₀ hx]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hh.le

structure FieldVersion (F : ℂ → ℂ) (H R : ℝ) (p : Polynomial ℝ) : Prop where
  global : Continuous F
  localField : DifferentiableOn ℂ F (Metric.ball 0 H)
  real : ∀ z : ℂ, ‖z‖ < H → F (conj z) = conj (F z)
  value : ∀ x : ℝ, |x| < H → F x = (polyField R p x : ℂ)

theorem fieldVersion_exists (p : Polynomial ℝ) (hh : 0 < H) (hR : H < R) :
    ∃ F, FieldVersion F H R p := by
  obtain ⟨G,hg,hc,he⟩ := polyField_disk R p
  refine ⟨G ∘ diskClamp H,?_,?_,?_,?_⟩
  · exact hg.continuousOn.comp_continuous (diskClamp_continuous hh)
      (fun z => by simpa using (diskClamp_bound hh z).trans_lt hR)
  · refine (hg.mono (Metric.ball_subset_ball hR.le)).congr ?_
    intro x hx
    have h : ‖x‖ < H := by simpa using hx
    simp [diskClamp_id hh h.le]
  · intro z hz
    have hn : ‖conj z‖ ≤ H := by simpa using hz.le
    simp only [Function.comp_apply,diskClamp_id hh hn,diskClamp_id hh hz.le,hc z (hz.trans hR)]
  intro x hx
  rw [Function.comp_apply,diskClamp_id hh (by simpa using hx.le),he x (hx.trans hR)]

theorem FieldVersion.quiet (hf : FieldVersion F H R p) (hB : 0 < B)
    (hk : ∀ s ∈ V, |s| ≤ K) (hH : B*K+B < H) : Quiet F B V :=
  quiet_of_disk hf.localField hf.real hk hH hB

omit [IsFiniteMeasure μ] in
theorem realCoord_bound (hB : PointLaw μ B) (hk : |s| ≤ K) :
    ∀ᵐ x ∂μ, |realCoord s x| ≤ B*K+B := by
  filter_upwards [hB.bounded] with x hx
  refine (abs_sub _ _).trans (add_le_add ?_ ((Complex.abs_im_le_norm x).trans hx))
  rw [abs_mul]
  exact mul_le_mul ((Complex.abs_re_le_norm x).trans hx) hk (abs_nonneg _) hB.positive.le

omit [IsFiniteMeasure μ] in
theorem coordMask_bound (hB : PointLaw μ B) (hk : |s| ≤ K) (A : Set ℂ) :
    ∀ᵐ y ∂coordMask μ s A, |y| ≤ B*K+B := by
  unfold coordMask
  apply (ae_map_iff (realCoord_continuous s).measurable.aemeasurable
    (measurableSet_le continuous_abs.measurable measurable_const)).mpr
  exact ae_restrict_of_ae (realCoord_bound hB hk)

theorem FieldVersion.fit (hf : FieldVersion F H R p) (hB : PointLaw μ B)
    (hk : |s| ≤ K) (hH : B*K+B < H) (hR : H < R) (A : Set ℂ) :
    FieldFit μ s A F R p := by
  constructor
  · filter_upwards [ae_restrict_of_ae (realCoord_bound hB hk)] with x hx
    rw [externalAt,project_horizontal]
    change (F (realCoord s x)).re = _
    rw [hf.value _ (hx.trans_lt hH),Complex.ofReal_re]
  obtain ⟨M,hm⟩ := polyField_bound p (hH.trans hR)
  exact Integrable.of_bound (polyField_measurable R p).aestronglyMeasurable M
    ((coordMask_bound hB hk A).mono hm)

end Directions.Mantle
