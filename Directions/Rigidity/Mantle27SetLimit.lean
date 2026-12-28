module

public import Directions.Rigidity.Mantle27SetCompact
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Recovering the limiting density by dominated countable additivity
-/

@[expose] public section

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology

namespace Directions.Mantle

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {f g w : X → ℝ} {S T : Set X} {z : ℕ → X → ℝ}

structure SetLimit (μ : Measure X) (z : ℕ → X → ℝ) (m : Set X → ℝ) : Prop where
  valid : ∀ n, Fraction μ (z n)
  limit : ∀ S, MeasurableSet S → Tendsto (fun n => ∫ x in S, z n x ∂μ) atTop (𝓝 (m S))

variable {m : Set X → ℝ}

omit [IsFiniteMeasure μ] in
theorem SetLimit.nonneg (h : SetLimit μ z m) (hs : MeasurableSet S) : 0 ≤ m S :=
  ge_of_tendsto (h.limit S hs) (Eventually.of_forall fun n => (h.valid n).set_nonneg _)

theorem SetLimit.bound (h : SetLimit μ z m) (hs : MeasurableSet S) : m S ≤ μ.real S :=
  le_of_tendsto (h.limit S hs) (Eventually.of_forall fun n => (h.valid n).set_le _)

omit [IsFiniteMeasure μ] in
theorem SetLimit.empty (h : SetLimit μ z m) : ENNReal.ofReal (m ∅) = 0 := by
  have ht : Tendsto (fun n => ∫ x in (∅ : Set X), z n x ∂μ) atTop (𝓝 0) := by
    simp
  rw [tendsto_nhds_unique (h.limit _ MeasurableSet.empty) ht,ENNReal.ofReal_zero]

theorem SetLimit.union (h : SetLimit μ z m) {u : ℕ → Set X}
    (hu : ∀ n, MeasurableSet (u n)) (hd : Pairwise (Function.onFun Disjoint u)) :
    ENNReal.ofReal (m (⋃ n, u n)) = ∑' n, ENNReal.ofReal (m (u n)) := by
  have hs : Summable (fun n => μ.real (u n)) := by
    have hh := hasSum_integral_iUnion hu hd
      ((integrable_const (μ := μ) (1:ℝ)).integrableOn)
    simpa only [setIntegral_const,smul_eq_mul,mul_one] using hh.summable
  have hm := Summable.of_nonneg_of_le (fun n => h.nonneg (hu n))
    (fun n => h.bound (hu n)) hs
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => h.nonneg (hu n)) hm]
  congr 1
  have ht := tendsto_tsum_of_dominated_convergence (f := fun j n => ∫ x in u n, z j x ∂μ)
    hs (fun n => h.limit _ (hu n)) (Eventually.of_forall (fun j n => by
      rw [Real.norm_eq_abs,abs_of_nonneg ((h.valid j).set_nonneg _)]
      exact (h.valid j).set_le _))
  exact tendsto_nhds_unique (h.limit _ (MeasurableSet.iUnion hu))
    (ht.congr (fun j => (integral_iUnion hu hd (h.valid j).integrable.integrableOn).symm))

theorem SetLimit.measure (h : SetLimit μ z m) :
    ∃ ν : Measure X, ν ≤ μ ∧ ∀ S, MeasurableSet S → ν.real S = m S := by
  let ν := Measure.ofMeasurable (fun S _ => ENNReal.ofReal (m S)) h.empty
    (fun _ hu hd => h.union hu hd)
  have he (S : Set X) (hs : MeasurableSet S) : ν S = ENNReal.ofReal (m S) :=
    Measure.ofMeasurable_apply _ hs
  refine ⟨ν,Measure.le_iff.mpr (fun S hs =>
    (he S hs).trans_le (ENNReal.ofReal_le_of_le_toReal (h.bound hs))),?_⟩
  intro S hs
  rw [measureReal_def,he S hs,ENNReal.toReal_ofReal (h.nonneg hs)]

theorem fraction_of_le {ν : Measure X} (h : ν ≤ μ) :
    Fraction μ (fun x => (ν.rnDeriv μ x).toReal) := by
  refine ⟨(ν.measurable_rnDeriv μ).ennreal_toReal,?_⟩
  filter_upwards [Measure.rnDeriv_le_one_of_le h] with x hx
  exact ⟨ENNReal.toReal_nonneg,by simpa using
    (ENNReal.toReal_mono ENNReal.one_ne_top hx)⟩

theorem SetLimit.density (h : SetLimit μ z m) :
    ∃ f : X → ℝ, Fraction μ f ∧ ∀ S, MeasurableSet S →
      Tendsto (fun n => ∫ x in S, z n x ∂μ) atTop (𝓝 (∫ x in S, f x ∂μ)) := by
  obtain ⟨ν,hn,he⟩ := h.measure
  have : IsFiniteMeasure ν := isFiniteMeasure_of_le μ hn
  refine ⟨_,fraction_of_le hn,?_⟩
  intro S hs
  rw [Measure.setIntegral_toReal_rnDeriv (Measure.absolutelyContinuous_of_le hn) S,he S hs]
  exact h.limit S hs

theorem Fraction.compact_sets [IsSeparable μ] (hz : ∀ n, Fraction μ (z n)) :
    ∃ (k : ℕ → ℕ) (f : X → ℝ), StrictMono k ∧ Fraction μ f ∧ ∀ S, MeasurableSet S →
      Tendsto (fun n => ∫ x in S, z (k n) x ∂μ) atTop (𝓝 (∫ x in S, f x ∂μ)) := by
  obtain ⟨k,hk,hs⟩ := Fraction.set_compact hz
  have ha (S : Set X) : ∃ a : ℝ, MeasurableSet S →
      Tendsto (fun n => ∫ x in S, z (k n) x ∂μ) atTop (𝓝 a) := by
    by_cases h : MeasurableSet S
    · obtain ⟨a,h₀⟩ := cauchySeq_tendsto_of_complete (hs S h)
      exact ⟨a,fun _ => h₀⟩
    exact ⟨0,fun hh => (h hh).elim⟩
  choose m hm using ha
  obtain ⟨f,hf,hl⟩ := (show SetLimit μ (z ∘ k) m from ⟨fun n => hz _,hm⟩).density
  exact ⟨k,f,hk,hf,hl⟩

end Directions.Mantle
