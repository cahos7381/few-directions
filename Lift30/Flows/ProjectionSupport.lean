module

public import Lift30.Flows.EmpiricalCloud
public import Lift30.Local.LocalScoreLaw
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-! # The product marginal supplies every spatial fiber used by the proof -/

@[expose] public section
noncomputable section
namespace Lift30

open Filter Topology Finset MeasureTheory

variable {I J : Type*} {D : PairCloud I J}

def projection (p : MacroPoint) : ℝ × ℝ := (p.1,p.2.1)

theorem continuous_projection : Continuous projection := by unfold projection; fun_prop

abbrev spatialLength : Measure ℝ := volume.restrict (Set.Icc (-12:ℝ) 12)

/-- Only the two unmarked coordinates have a prescribed product limit. -/
def PairCloud.ProductLimit (D : PairCloud I J) (ν : Measure ℝ) : Prop :=
  ∀ f : C(ℝ × ℝ,ℝ), (∀ z, f z ∈ Set.Icc (0:ℝ) 1) →
    Tendsto (fun n => D.empirical n (f ∘ projection)) atTop
      (𝓝 (∫ z, f z ∂(spatialLength.prod ν)))

theorem PairCloud.ProductLimit.reindex {ν : Measure ℝ} (h : D.ProductLimit ν)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) : (D.reindex φ).ProductLimit ν :=
  fun f hf => (h f hf).comp hφ.tendsto_atTop

theorem spatial_support {x : ℝ} (hx : |x| < 5) : x ∈ spatialLength.support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  unfold spatialLength
  rw [Measure.restrict_apply' measurableSet_Icc]
  apply Measure.measure_pos_of_mem_nhds
  have hh := abs_lt.mp hx
  exact inter_mem hU (Icc_mem_nhds (by linarith) (by linarith))

theorem marginal_support {ν : Measure ℝ} [SFinite ν] {x v : ℝ}
    (hx : |x| < 5) (hv : v ∈ ν.support) : (x,v) ∈ (spatialLength.prod ν).support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hU
  obtain ⟨V,hV,T,hT,hs⟩ := mem_nhds_prod_iff.mp hU
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos ((Measure.mem_support_iff_forall _).mp (spatial_support hx) _ hV).ne'
    ((Measure.mem_support_iff_forall _).mp hv _ hT).ne'

theorem three_speeds (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    ∃ s ∈ ν.support, ∃ t ∈ ν.support, ∃ r ∈ ν.support, s ≠ t ∧ s ≠ r ∧ t ≠ r := by
  have h : ∀ᵐ x ∂ν, x ∈ ν.support := Measure.support_mem_ae
  have hne : ∀ x : ℝ, ∀ᵐ y ∂ν, y ≠ x := by
    intro x
    rw [ae_iff]
    simp
  obtain ⟨s,hs⟩ := h.exists
  obtain ⟨t,ht,hts⟩ := (h.and (hne s)).exists
  obtain ⟨r,hr,hrs,hrt⟩ := (h.and ((hne s).and (hne t))).exists
  exact ⟨s,hs,t,ht,r,hr,hts.symm,hrs.symm,hrt.symm⟩

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : WindowEncoding D X} {μ : ProbabilityMeasure X}

theorem WindowEncoding.full (A : WindowEncoding D X) (hw : Tendsto A.law atTop (𝓝 μ))
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hproj : D.ProductLimit ν)
    (x v : ℝ) (hx : |x| < 5) (hv : v ∈ ν.support) :
    ∃ a b, (x,v,a,b) ∈ A.support μ := by
  have he : (x,v) ∈ projection '' A.support μ := by
    by_contra hno
    have hc := ((A.compact_support μ).image continuous_projection).isClosed
    obtain ⟨f,hzero,hone,hf⟩ := exists_continuous_zero_one_of_isClosed hc
      (isClosed_singleton (x:=(x,v))) (by simpa using hno)
    have hpos : 0 < ∫ z, f z ∂(spatialLength.prod ν) := by
      have hi : Integrable f (spatialLength.prod ν) := Integrable.of_bound
        f.continuous.aestronglyMeasurable 1 (Eventually.of_forall (fun y => by
          rw [Real.norm_eq_abs,abs_of_nonneg (hf y).1]; exact (hf y).2))
      apply (integral_pos_iff_support_of_nonneg (fun y => (hf y).1) hi).mpr
      apply (Measure.mem_support_iff_forall _).mp (marginal_support hx hv)
      have h₁ : f (x,v) = 1 := hone (Set.mem_singleton _)
      exact f.continuous.continuousAt.eventually_ne (by rw [h₁]; norm_num : f (x,v) ≠ 0)
    have hz : (∫ z, f (projection (A.read z)) ∂(μ : Measure X)) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [Measure.support_mem_ae] with z hz
      exact hzero (Set.mem_image_of_mem projection (Set.mem_image_of_mem A.read hz))
    have ht := tendsto_nhds_unique (hproj f hf)
      (A.limit hw _ (f.continuous.comp continuous_projection))
    simp only [Function.comp_apply,hz,mul_zero] at ht
    exact hpos.ne' ht
  obtain ⟨⟨y,w,a,b⟩,hmem,hval⟩ := he
  change (y,w) = (x,v) at hval
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hval
  exact ⟨a,b,hmem⟩

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    {G : SortedGrid D}

theorem LocalScoreLaw.no_empirical_witness (P : LocalScoreLaw G Ω)
    (A : WindowEncoding D X) (hw : Tendsto A.law atTop (𝓝 μ))
    {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]
    (hν : Set.Icc (-1:ℝ) 1 ∈ ae ν) (hproj : D.ProductLimit ν)
    {η δ β γ : ℝ} {k : ℕ → J} {τ : J → ℝ} {W : Set J} {L : ℕ → Finset J}
    (hδ : 0 < δ) (hη : 0 < η) (hr : D.RichLabel k δ η)
    (hβ : 0 < β) (hγ : 0 < γ)
    (ht : ∀ n j, D.t n j = τ j/D.radius n)
    (hL : ∀ n j, j ∈ L n → j ∈ W ∧ |τ j| ≤ D.radius n)
    (hunit : ∀ n, HeavyBound τ (D.c n) W (D.radius n) 1)
    (hwitness : ∀ n, SingleWitness τ (D.c n) W (L n) (D.radius n) β γ (k n)) :
    False := by
  obtain ⟨s,hs,t,ht',r,hr',hst,hsr,htr⟩ := three_speeds ν
  have hb : ∀ v ∈ ν.support, |v| ≤ 1 :=
    fun _ hv => abs_le.mpr (Measure.support_subset_of_isClosed isClosed_Icc hν hv)
  exact P.no_witness (A.compact_support μ) (A.moments hw) (A.inside hw) (A.outside hw)
    hb (A.full hw hproj) hs ht' hr' hst hsr htr hδ hη hr hβ hγ ht hL hunit hwitness

end Lift30
