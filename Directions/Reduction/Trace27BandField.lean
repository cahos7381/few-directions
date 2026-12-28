module

public import Directions.Reduction.Trace27RadialPoint

/-!
# A jointly measurable canonical field of ordinary projection slices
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

variable {ρ : Measure (ℝ × ℝ)} {X : Set ℝ} {R s t : ℝ}

def bandRate (ρ : Measure (ℝ × ℝ)) (z : ℝ × ℝ) (X : Set ℝ) :=
  liminf (fun n : ℕ => bandMass ρ z.1 (-z.2) X (precision n)) atTop

theorem bandMass_meas [IsFiniteMeasure ρ] (hx : MeasurableSet X) (h : ℝ) :
    Measurable (fun z : ℝ × ℝ => bandMass ρ z.1 (-z.2) X h) := by
  let W := {w : (ℝ × ℝ) × (ℝ × ℝ) | w.2 ∈ band w.1.1 (-w.1.2) h X}
  have hw : MeasurableSet W := by
    change MeasurableSet ({w : Pair | w.2.1 ∈ X} ∩
      ({w : Pair | -w.1.2-h < intercept w.1.1 w.2} ∩
        {w : Pair | intercept w.1.1 w.2 ≤ -w.1.2+h}))
    apply MeasurableSet.inter ((measurable_fst.comp measurable_snd) hx)
    unfold intercept
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (by fun_prop) (by fun_prop))
  exact (measurable_measure_prodMk_left (ν := ρ) hw).ennreal_toReal.div_const (2*h)

theorem bandRate_meas [IsFiniteMeasure ρ] (hx : MeasurableSet X) :
    Measurable (fun z : ℝ × ℝ => bandRate ρ z X) :=
  Measurable.liminf (fun n => bandMass_meas hx (precision n))

def field (ρ : Measure (ℝ × ℝ)) (R : ℝ) (z : ℝ × ℝ) :=
  law R (bandRate ρ z univ) (fun q => bandRate ρ z (Iic q))

instance finite_field (ρ : Measure (ℝ × ℝ)) (R : ℝ) (z : ℝ × ℝ) :
    IsFiniteMeasure (field ρ R z) := by unfold field; infer_instance

theorem field_meas (ρ : Measure (ℝ × ℝ)) [IsFiniteMeasure ρ] (R : ℝ) :
    Measurable (field ρ R) :=
  measurable_law R (bandRate_meas MeasurableSet.univ)
    (fun _ => bandRate_meas measurableSet_Iic)

theorem bandRate_eq [IsFiniteMeasure ρ] (hn : Normal ρ (intercept s) t)
    (hx : Horizon X) : bandRate ρ (s,-t) X = rate ρ (intercept s) t X := by
  have ht : Tendsto precision atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨precision_limit,Eventually.of_forall precision_pos⟩
  simp only [bandRate,neg_neg]
  exact ((bandMass_limit (ρ := ρ) (s := s) (X := X) (hn X hx)).comp ht).liminf_eq

theorem field_eq [IsFiniteMeasure ρ] (R : ℝ) (hn : Normal ρ (intercept s) t) :
    field ρ R (s,-t) = fiberLaw R ρ (intercept s) t := by
  have he : (fun q : ℚ => bandRate ρ (s,-t) (Iic q)) = cuts ρ (intercept s) t :=
    funext fun q => bandRate_eq hn (lower_mask q)
  rw [field,bandRate_eq hn (Or.inl rfl),he]
  rfl

theorem field_slice [IsFiniteMeasure ρ] (hr : 0 ≤ R) (hb : HorizontalBound ρ R) (s : ℝ) :
    ∀ᵐ t : ℝ, OrdinarySlice ρ s t (field ρ R (s,-t)) := by
  filter_upwards [normal_ae ρ (intercept s),fiberData_ae (intercept_measurable s) hr hb]
    with t hn hd
  rw [field_eq R hn]
  exact hd

theorem field_neg [IsFiniteMeasure ρ] (hr : 0 ≤ R) (hb : HorizontalBound ρ R) (s : ℝ) :
    ∀ᵐ t : ℝ, OrdinarySlice ρ s (-t) (field ρ R (s,t)) := by
  have hn := (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae
    (field_slice hr hb s)
  simpa only [neg_neg] using hn

end CutKernel

end Trace
end Directions
