module

public import Directions.Reduction.Trace27Aperture

/-!
# A Borel angular density computed either from cones or slope measures
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter Chord
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {γ : Measure ℝ} {X Y : Set ℝ} {R s : ℝ} {p : ℝ × ℝ}

abbrev ViewPoint := ℝ × (ℝ × ℝ)

def view (z : ViewPoint) := (z.1,-intercept z.1 z.2)

theorem view_meas : Measurable view := by unfold view intercept; fun_prop

def aperture (ρ : Measure (ℝ × ℝ)) (Y : Set ℝ) (z : ViewPoint) (h : ℝ) :=
  coneMass (column ρ Y) z.1 (intercept z.1 z.2) z.2.1 h / (2*h)

def coneRate (ρ : Measure (ℝ × ℝ)) (Y : Set ℝ) (z : ViewPoint) :=
  liminf (fun n : ℕ => aperture ρ Y z (precision n)) atTop

theorem aperture_meas (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (Y : Set ℝ) (h : ℝ) :
    Measurable (fun z : ViewPoint => aperture ρ Y z h) := by
  let W := {w : ViewPoint × (ℝ × ℝ) | w.2 ∈ coneAt w.1.1
    (intercept w.1.1 w.1.2) w.1.2.1 h}
  have hw : MeasurableSet W := by
    change MeasurableSet {w : ViewPoint × (ℝ × ℝ) |
      |intercept w.1.1 w.2 - intercept w.1.1 w.1.2| < h * |w.2.1-w.1.2.1|}
    unfold intercept
    exact measurableSet_lt (by fun_prop) (by fun_prop)
  exact (measurable_measure_prodMk_left (ν := column ρ Y) hw).ennreal_toReal.div_const (2*h)

theorem coneRate_meas (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (Y : Set ℝ) :
    Measurable (coneRate ρ Y) :=
  Measurable.liminf (fun n => aperture_meas ρ Y (precision n))

theorem precision_right : Tendsto precision atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨precision_limit,Eventually.of_forall precision_pos⟩

theorem angular_rate_ae [IsFiniteMeasure ρ] (hg : Apart X Y) (hy : MeasurableSet Y)
    (hp : p.1 ∈ X) :
    ∀ᵐ s : ℝ, coneRate ρ Y (s,p) = lineDensity (angular ρ Y p) s := by
  filter_upwards [lineDensity_ae (angular ρ Y p)] with s hd
  have ht := (open_limit hd).comp precision_right
  have he (h : ℝ) : openRate (angular ρ Y p) s h = aperture ρ Y (s,p) h := by
    rw [openRate,angular_cone ρ hg hy hp]
    rfl
  simpa only [Function.comp_def,he,coneRate] using ht.liminf_eq

theorem ordinary_rate [IsFiniteMeasure ρ] [IsFiniteMeasure γ]
    (hp : HorizontalBound ρ R) (hy : Horizon Y)
    (ho : OrdinarySlice ρ s (intercept s p) γ) :
    ENNReal.ofReal (coneRate ρ Y (s,p)) =
      ∫⁻ y in Y, ENNReal.ofReal |y-p.1| ∂γ := by
  have ht := column_slice ho hy
  have hb := column_bound hp Y
  have hi := ordinary_box ht hb
  have hlim := ((cone_limit ht hb hi p.1).div_const 2).comp precision_right
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hlim
  have he : coneRate ρ Y (s,p) = ∫ y, |y-p.1| ∂γ.restrict Y := by
    apply Tendsto.liminf_eq
    apply hlim.congr'
    filter_upwards with n
    simp only [Function.comp_apply,aperture]
    ring
  have hi' : Integrable (fun y => |y-p.1|) (γ.restrict Y) := by
    apply (integrable_const (R+|p.1|)).mono' (by fun_prop)
    filter_upwards [hi] with y hy'
    rw [Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add (abs_le.mpr hy') le_rfl)
  rw [he]
  exact ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall (fun _ => abs_nonneg _))

end CutKernel

end Trace
end Directions
