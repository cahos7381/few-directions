module

public import Directions.Rigidity.Mantle27Rows

/-!
# Recovering a common operator from a countable class of tests
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g w : X → ℝ} {S T : Set X} {z : ℕ → X → ℝ} {C : ℝ}
  {K : X → X → ℝ} {Q : ℕ → X → X → ℝ}
variable {𝒜 : Set (Set X)} {U : Set X → X → ℝ}

open scoped symmDiff

theorem WeakTests.of_dense (hd : μ.MeasureDense 𝒜)
    (hz : ∀ n, Fraction μ (z n)) (hf : Fraction μ f)
    (hs : ∀ S ∈ 𝒜, Tendsto (fun n => ∫ x in S, z n x ∂μ) atTop (𝓝 (∫ x in S, f x ∂μ))) :
    WeakTests μ z f := by
  apply WeakTests.of_sets (fun _ => (hz _).box) hf.box
  intro S hS
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨T,ht,htt⟩ := hd.approx S hS (measure_ne_top _ _) (ε/3) (by positivity)
  have hT := hd.measurable _ ht
  have h₀ : μ.real (S ∆ T) < ε/3 := ENNReal.toReal_lt_of_lt_ofReal htt
  filter_upwards [Metric.tendsto_nhds.mp (hs _ ht) (ε/3) (by positivity)] with n hn
  have h₁ := ((hz n).set_gap hS hT).trans_lt h₀
  have h₂ := (hf.set_gap hS hT).trans_lt h₀
  rw [dist_comm] at h₂
  exact (dist_triangle4 _ _ _ _).trans_lt
    ((add_lt_add (add_lt_add h₁ hn) h₂).trans_eq (by ring))

structure RowLimits (μ : Measure X) (Q : ℕ → X → X → ℝ) (C : ℝ)
    (𝒜 : Set (Set X)) (U : Set X → X → ℝ) : Prop where
  terms : ∀ n, RowBound μ (Q n) C
  dense : μ.MeasureDense 𝒜
  limit : ∀ S ∈ 𝒜, StrongTests μ (fun n => potential μ (Q n) (mark S)) (U S)

structure RowTarget (μ : Measure X) (C : ℝ)
    (𝒜 : Set (Set X)) (U : Set X → X → ℝ) (f w : X → ℝ) : Prop where
  fraction : Fraction μ w
  value : ∀ S ∈ 𝒜, (∫ x in S, w x ∂μ) = (∫ x, U S x*f x ∂μ)/C

theorem RowLimits.test (h : RowLimits μ Q C 𝒜 U)
    (hz : ∀ n, Fraction μ (z n)) (hw : WeakTests μ z f) (hS : S ∈ 𝒜) :
    Tendsto (fun n => ∫ x in S, scaledPotential μ (Q n) C (z n) x ∂μ)
      atTop (𝓝 ((∫ x, U S x*f x ∂μ)/C)) := by
  apply (((h.limit S hS).weak hw (fun _ => (hz _).box)).div_const _).congr'
  refine Eventually.of_forall fun n => ?_
  have hs := h.dense.measurable S hS
  dsimp only
  rw [← integral_mark hs,(h.terms n).scaled_pairing (hz n) (fraction_mark hs),
    interact_eq_potential (h.terms _).integrable (hz _).box (fraction_mark hs).box]

theorem RowLimits.weak (h : RowLimits μ Q C 𝒜 U)
    (hz : ∀ n, Fraction μ (z n)) (hw : WeakTests μ z f) (ht : RowTarget μ C 𝒜 U f w) :
    WeakTests μ (fun n => scaledPotential μ (Q n) C (z n)) w := by
  apply WeakTests.of_dense h.dense (fun _ => (h.terms _).fraction (hz _)) ht.fraction
  intro S hs
  rw [ht.value S hs]
  exact h.test hz hw hs

theorem RowLimits.target [IsSeparable μ] (h : RowLimits μ Q C 𝒜 U) (hf : Fraction μ f) :
    ∃ w, RowTarget μ C 𝒜 U f w := by
  obtain ⟨k,w,hk,hw,ht⟩ := Fraction.weak_compact (fun n => (h.terms n).fraction hf)
  refine ⟨w,hw,?_⟩
  intro S hs
  have hm := h.dense.measurable S hs
  have hh : WeakTests μ (fun _ => f) f := fun _ _ => tendsto_const_nhds
  have hv := ht (mark S) (fraction_mark hm).integrable
  simp_rw [integral_mark hm] at hv
  exact tendsto_nhds_unique hv ((h.test (fun _ => hf) hh hs).comp hk.tendsto_atTop)

end Directions.Mantle
