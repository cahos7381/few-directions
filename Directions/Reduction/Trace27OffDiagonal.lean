module

public import Directions.Reduction.Trace27RankOne

/-!
# Extending separated moments to the diagonal without any a priori second-moment bound
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {Z : Ω → Measure ℝ} {γ : Measure ℝ} {L : ℝ}

/-- Geometric separation by a positive distance, as used in the trace formula. -/
def Apart (s t : Set ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ s, ∀ y ∈ t, ε ≤ |x - y|

theorem Apart.symm {s t : Set ℝ} (h : Apart s t) : Apart t s := by
  obtain ⟨ε, hε, hh⟩ := h
  exact ⟨ε, hε, fun x hx y hy => (hh y hy x hx).trans_eq (abs_sub_comm _ _)⟩

theorem Apart.mono {s t u v : Set ℝ} (h : Apart s t) (hu : u ⊆ s) (hv : v ⊆ t) :
    Apart u v := by
  obtain ⟨ε, hε, hh⟩ := h
  exact ⟨ε, hε, fun x hx y hy => hh x (hu hx) y (hv hy)⟩

theorem apart_open {a b : ℝ} (h : a < b) : Apart (Iio a) (Ioi b) := by
  refine ⟨b - a, sub_pos.mpr h, fun x hx y hy => ?_⟩
  exact (sub_le_sub (le_of_lt hy) (le_of_lt hx)).trans
    ((le_abs_self _).trans_eq (abs_sub_comm y x))

theorem measurable_square [∀ ω, IsFiniteMeasure (Z ω)] (hZ : Measurable Z) :
    Measurable (fun ω => (Z ω).prod (Z ω)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  have h (t : Set ℝ) (ht : MeasurableSet t) : Measurable fun ω => Z ω t :=
    (Measure.measurable_coe ht).comp hZ
  have hu : Measurable fun ω => ((Z ω).prod (Z ω)) univ := by
    have he (ω : Ω) : ((Z ω).prod (Z ω)) univ = Z ω univ * Z ω univ := by
      rw [← univ_prod_univ, Measure.prod_prod]
    simp_rw [he]
    exact (h _ MeasurableSet.univ).mul (h _ MeasurableSet.univ)
  induction s, hs using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => simp
  | basic s hs =>
    obtain ⟨s, hs, t, ht, rfl⟩ := hs
    simp_rw [Measure.prod_prod]
    exact (h s hs).mul (h t ht)
  | compl s hs ih =>
    simp_rw [measure_compl hs (measure_ne_top _ _)]
    exact hu.sub ih
  | iUnion s hd hm ih =>
    simp_rw [measure_iUnion hd hm]
    exact Measurable.tsum ih

/-- The averaged product measure can have infinite mass until the off-diagonal
calculation is completed. -/
def squareMean (P : Measure Ω) (Z : Ω → Measure ℝ) : Measure (ℝ × ℝ) :=
  P.bind (fun ω => (Z ω).prod (Z ω))

theorem self_prod_diagonal (γ : Measure ℝ) [IsFiniteMeasure γ] [NullSingletonClass γ] :
    (γ.prod γ) (diagonal ℝ) = 0 := by
  have hp (x : ℝ) : Prod.mk x ⁻¹' diagonal ℝ = {x} := by
    ext y
    exact eq_comm
  rw [Measure.prod_apply measurableSet_diagonal]
  simp only [hp, measure_singleton, lintegral_zero]

theorem squareMean_diagonal [∀ ω, IsFiniteMeasure (Z ω)]
    (hZ : Measurable Z) (ha : ∀ᵐ ω ∂P, NullSingletonClass (Z ω)) :
    squareMean P Z (diagonal ℝ) = 0 := by
  rw [squareMean, Measure.bind_apply measurableSet_diagonal (measurable_square hZ).aemeasurable]
  have he : (fun ω => (Z ω).prod (Z ω) (diagonal ℝ)) =ᵐ[P] fun _ => 0 := by
    filter_upwards [ha] with ω h
    exact self_prod_diagonal _
  rw [lintegral_congr_ae he, lintegral_zero]


theorem off_diagonal_cover :
    (diagonal ℝ)ᶜ =
      ⋃ a : ℚ, ⋃ b : ℚ, ⋃ (_ : a < b),
        Iio (a : ℝ) ×ˢ Ioi (b : ℝ) ∪ Ioi (b : ℝ) ×ˢ Iio (a : ℝ) := by
  ext p
  simp only [mem_compl_iff, mem_diagonal_iff, mem_iUnion, mem_union, mem_prod, mem_Iio, mem_Ioi]
  constructor
  · intro h
    rcases lt_or_gt_of_ne h with h|h
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn h
      obtain ⟨b, hb, hb'⟩ := exists_rat_btwn ha'
      exact ⟨a, b, by exact_mod_cast hb, Or.inl ⟨ha, hb'⟩⟩
    · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn h
      obtain ⟨b, hb, hb'⟩ := exists_rat_btwn ha'
      exact ⟨a, b, by exact_mod_cast hb, Or.inr ⟨hb', ha⟩⟩
  · rintro ⟨a, b, hab, he⟩
    have h : (a : ℝ) < b := by exact_mod_cast hab
    rcases he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact (hx.trans (h.trans hy)).ne
    · exact (hy.trans (h.trans hx)).ne'

/-- A finite reference product bound is needed only on separated rectangles.
The candidate mean measure is not assumed to be finite or sigma-finite. -/
theorem ext_apart {M N : Measure (ℝ × ℝ)} [IsFiniteMeasure M]
    (hm : M (diagonal ℝ) = 0) (hn : N (diagonal ℝ) = 0)
    (h : ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t → Apart s t →
      M (s ×ˢ t) = N (s ×ˢ t)) : M = N := by
  have hlocal : ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t → Apart s t →
      M.restrict (s ×ˢ t) = N.restrict (s ×ˢ t) := by
    intro s t sms smt hs
    apply Measure.ext_prod
    intro u v hu hv
    rw [Measure.restrict_apply (hu.prod hv), Measure.restrict_apply (hu.prod hv),
      prod_inter_prod]
    exact h _ _ (hu.inter sms) (hv.inter smt) (hs.mono inter_subset_right inter_subset_right)
  have he : M.restrict (diagonal ℝ)ᶜ = N.restrict (diagonal ℝ)ᶜ := by
    rw [off_diagonal_cover]
    apply Measure.restrict_iUnion_congr.mpr
    intro a
    apply Measure.restrict_iUnion_congr.mpr
    intro b
    by_cases hab : a < b
    case neg => simp [hab]
    simp only [hab, iUnion_true]
    have ha := apart_open (show (a : ℝ) < b by exact_mod_cast hab)
    exact Measure.restrict_union_congr.mpr ⟨hlocal _ _ measurableSet_Iio measurableSet_Ioi ha,
      hlocal _ _ measurableSet_Ioi measurableSet_Iio ha.symm⟩
  rw [Measure.restrict_eq_self_of_ae_mem (s := (diagonal ℝ)ᶜ) (compl_mem_ae_iff.mpr hm),
    Measure.restrict_eq_self_of_ae_mem (s := (diagonal ℝ)ᶜ) (compl_mem_ae_iff.mpr hn)] at he
  exact he


/-- Real mixed moments and the corresponding product-measure statement agree
on each measurable rectangle. -/
theorem squareMean_rect [IsFiniteMeasure γ] [∀ ω, IsFiniteMeasure (Z ω)]
    (hZ : Measurable Z) {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (γ.prod γ) (s ×ˢ t) = squareMean P Z (s ×ˢ t) ↔
      Integrable (fun ω => (Z ω).real s * (Z ω).real t) P ∧
      (∫ ω, (Z ω).real s * (Z ω).real t ∂P) = γ.real s * γ.real t := by
  let f := fun ω => (Z ω).real s * (Z ω).real t
  have hf : Measurable f :=
    ((Measure.measurable_coe hs).comp hZ).ennreal_toReal.mul
      ((Measure.measurable_coe ht).comp hZ).ennreal_toReal
  have hnn : 0 ≤ᵐ[P] f := ae_of_all _ fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg
  have he : squareMean P Z (s ×ˢ t) = ∫⁻ ω, ENNReal.ofReal (f ω) ∂P := by
    rw [squareMean, Measure.bind_apply (hs.prod ht) (measurable_square hZ).aemeasurable]
    apply lintegral_congr
    intro ω
    unfold f Measure.real
    rw [Measure.prod_prod, ← ENNReal.toReal_mul, ENNReal.ofReal_toReal (by finiteness)]
  constructor
  · intro h
    have hi : Integrable f P := (lintegral_ofReal_ne_top_iff_integrable
      hf.aestronglyMeasurable hnn).mp (by rw [← he, ← h]; finiteness)
    refine ⟨hi, ?_⟩
    change (∫ ω, f ω ∂P) = _
    rw [integral_eq_lintegral_of_nonneg_ae hnn hf.aestronglyMeasurable, ← he, ← h,
      Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  · rintro ⟨hi, h⟩
    change (∫ ω, f ω ∂P) = _ at h
    rw [he, ← ofReal_integral_eq_lintegral_ofReal hi hnn, h, Measure.prod_prod]
    unfold Measure.real
    rw [← ENNReal.toReal_mul, ENNReal.ofReal_toReal (by finiteness)]

def ApartMoments (P : Measure Ω) (Z : Ω → Measure ℝ) (γ : Measure ℝ) : Prop :=
  ∀ s t : Set ℝ, MeasurableSet s → MeasurableSet t → Apart s t →
    Integrable (fun ω => (Z ω).real s * (Z ω).real t) P ∧
    (∫ ω, (Z ω).real s * (Z ω).real t ∂P) = γ.real s * γ.real t

theorem second_of_apart [IsFiniteMeasure γ] [NullSingletonClass γ]
    [∀ ω, IsFiniteMeasure (Z ω)] (hZ : Measurable Z)
    (ha : ∀ᵐ ω ∂P, NullSingletonClass (Z ω)) (h : ApartMoments P Z γ) :
    SecondMoments P Z γ := by
  have he := ext_apart (self_prod_diagonal γ) (squareMean_diagonal hZ ha)
    (fun s t hs ht hh => (squareMean_rect hZ hs ht).mpr (h s t hs ht hh))
  intro s t hs ht
  exact (squareMean_rect hZ hs ht).mp (by rw [he])

theorem apart_contradiction [IsProbabilityMeasure P] [IsFiniteMeasure γ]
    [NullSingletonClass γ] [∀ ω, IsFiniteMeasure (Z ω)]
    (hd : 0 < radius γ) (hm : MinAtZero γ) (hl : L ≤ 3 / 2 * radius γ)
    (hZ : Measurable Z) (ha : ∀ᵐ ω ∂P, NullSingletonClass (Z ω))
    (h : ApartMoments P Z γ) (ht : ∀ᵐ ω ∂P, IntervalTests L (Z ω)) : False :=
  mixed_contradiction hd hm hl (second_of_apart hZ ha h) ht

end Trace
end Directions
