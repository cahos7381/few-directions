module

public import Lift30.Local.LocalTriangleLogs
public import Lift30.Local.LocalSliding

/-! # Bounding the expected count by Cesàro returns along one particle -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift.LocalTriangle

open Directions.LatticeGap Rank
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Flow Ω} {A : Ω → ℤ → ℝ} {d n : ℕ}

structure Follower (F : Flow Ω) (μ : Measure Ω) (A : Ω → ℤ → ℝ) : Prop where
  stationary : F.Stationary μ
  measurable : ∀ j, Measurable (fun ω => A ω j)
  shift : ∀ j, ∀ᵐ ω ∂μ, ∀ k,
    A ω (j+k)-A ω j = A (F.follow.move j ω) k - A (F.follow.move j ω) 0

def event (F : Flow Ω) (A : Ω → ℤ → ℝ) (p : Record) : Set Ω :=
  {ω | nearLog F A ω p.1 p.2.1 p.2.2}

def mass (μ : Measure Ω) (A : Ω → ℤ → ℝ) (j : ℤ) :=
  μ.real {ω | |A ω j-A ω 0| ≤ Real.log 2}

def samples (d n : ℕ) := ranks n ×ˢ Tail.axis (d*n) ×ˢ Tail.axis (d*n)

omit [MeasurableSpace Ω] in
theorem count_eq (F : Flow Ω) (A : Ω → ℤ → ℝ) (d n : ℕ) :
    (fun ω => (count F A d n ω : ℝ)) =
      fun ω => ∑ p ∈ samples d n, (event F A p).indicator (1 : Ω → ℝ) ω := by
  funext ω
  simp only [count,records,← sum_boole,samples,Set.indicator,event,Set.mem_ofPred_eq,Pi.one_apply]
  exact sum_congr rfl fun p _ => by
    by_cases he : nearLog F A ω p.1 p.2.1 p.2.2 <;> simp [he]

namespace Follower

variable (h : Follower F μ A)
include h

theorem event_measurable (p : Record) : MeasurableSet (event F A p) := by
  have hm := (h.stationary.space p.1).measurable
  exact measurableSet_le (continuous_abs.measurable.comp
    (((h.measurable p.2.1).comp hm).sub ((h.measurable p.2.2).comp hm)))
    measurable_const

theorem event_real (p : Record) :
    μ.real (event F A p) = mass μ A (p.2.1-p.2.2) := by
  rcases p with ⟨i,j,k⟩
  have hp := (h.stationary.follow k).comp (h.stationary.space i)
  have hm : MeasurableSet {ω | |A ω (j-k)-A ω 0| ≤ Real.log 2} :=
    measurableSet_le (continuous_abs.measurable.comp ((h.measurable (j-k)).sub (h.measurable 0))) measurable_const
  change _ = μ.real {ω | |A ω (j-k)-A ω 0| ≤ Real.log 2}
  rw [← hp.measureReal_preimage hm.nullMeasurableSet]
  apply measureReal_congr
  filter_upwards [(h.stationary.space i).quasiMeasurePreserving.ae (h.shift k)] with ω hw
  have he := hw (j-k)
  rw [add_sub_cancel] at he
  simp only [event,nearLog,Set.mem_preimage,Set.mem_ofPred_eq,Function.comp_apply,he]

theorem measurable_count (d n : ℕ) : Measurable (fun ω => (count F A d n ω : ℝ)) := by
  rw [count_eq]
  exact Finset.measurable_sum _ fun p _ => measurable_const.indicator (h.event_measurable p)

variable [IsFiniteMeasure μ]

theorem integrable_count (d n : ℕ) : Integrable (fun ω => (count F A d n ω : ℝ)) μ := by
  rw [count_eq]
  exact integrable_finsetSum _ fun p _ => (integrable_const _).indicator (h.event_measurable p)

theorem integral_count (d n : ℕ) :
    (∫ ω, (count F A d n ω : ℝ) ∂μ) =
      ∑ p ∈ samples d n, mass μ A (p.2.1-p.2.2) := by
  rw [count_eq,integral_finsetSum]
  · exact sum_congr rfl fun p _ => (integral_indicator_one (h.event_measurable p)).trans
      (h.event_real p)
  exact fun p _ => (integrable_const _).indicator (h.event_measurable p)

theorem integral_bound (d n : ℕ) :
    (∫ ω, (count F A d n ω : ℝ) ∂μ) ≤
      ((ranks n).card:ℝ) * ((Tail.axis (d*n)).card:ℝ) *
        ∑ j ∈ intWindow 1 (2*d*n), mass μ A j := by
  let J := Tail.axis (d*n)
  have hu (i : ℤ) (hi : i ∈ J) : (∑ j ∈ J, mass μ A (i-j)) ≤
      ∑ j ∈ intWindow 1 (2*d*n), mass μ A j := by
    have hh : J.image (fun j => i-j) ⊆ intWindow 1 (2*d*n) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      simp only [J,Tail.axis,mem_Icc,intWindow,one_mul,mul_assoc] at hi hy ⊢
      omega
    rw [← sum_image (s:=J) (f:=mass μ A) (g:=fun j => i-j)
      (fun _ _ _ _ he => sub_right_injective he)]
    exact sum_le_sum_of_subset_of_nonneg hh fun _ _ _ => measureReal_nonneg
  rw [h.integral_count,samples,sum_product]
  simp only [sum_product,sum_const,nsmul_eq_mul]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [sum_const,nsmul_eq_mul] using (sum_le_sum (s:=J) hu)

end Follower
end Directions.BandGap.Lift.LocalTriangle
