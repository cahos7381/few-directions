module

public import Lift30.Local.LocalInvariant
/-!
# Escape in Cesàro probability from closed sets

If all invariant extensions vanish on a fixed closed set, then its
occupation frequency goes to zero in mean from every initial extension.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

theorem lawAverage_real {X : Type*} [MeasurableSpace X]
    (m : ℕ → ProbabilityMeasure X) (n : ℕ) (A : Set X) :
    (lawAverage m n : Measure X).real A =
      (∑ i ∈ Finset.range (n+1), (m i : Measure X).real A)/(↑(n+1):ℝ) := by
  simp only [Measure.real_def,lawAverage_apply,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),div_eq_inv_mul]

theorem converge_by_extraction {X : Type*} {l : Filter X} {x : ℕ → X}
    (he : ∀ v : ℕ → ℕ, Tendsto v atTop atTop →
      ∃ s : ℕ → ℕ, Tendsto (x ∘ v ∘ s) atTop l) :
    Tendsto x atTop l := by
  rw [tendsto_def]
  intro A hA
  change ∀ᶠ n in atTop, x n ∈ A
  by_contra hh
  choose v hv hn using frequently_atTop.mp (not_eventually.mp hh)
  obtain ⟨s,hs⟩ := he v (tendsto_atTop_mono hv tendsto_id)
  obtain ⟨n,h⟩ := (show ∀ᶠ n in atTop, x (v (s n)) ∈ A from hs hA).exists
  exact hn _ h

variable {B Z : Type*} [TopologicalSpace B] [PolishSpace B] [MeasurableSpace B] [BorelSpace B]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ρ : ProbabilityMeasure B} {m : ℕ → ProbabilityMeasure (B × Z)}
    {U : B × Z → B × Z} {A : Set (B × Z)}

def InvariantNull (ρ : ProbabilityMeasure B) (U : B × Z → B × Z) (A : Set (B × Z)) : Prop :=
  ∀ π : ProbabilityMeasure (B × Z), (π : Measure (B × Z)).fst = (ρ : Measure B) →
    MeasurePreserving U (π : Measure (B × Z)) (π : Measure (B × Z)) →
      (π : Measure (B × Z)) A = 0

theorem InvariantNull.escape (h : InvariantNull ρ U A) (hU : Continuous U) (hA : IsClosed A)
    (hm : ∀ n, (m n).map Prod.fst = ρ) (hstep : ∀ n, (m n).map U = m (n+1)) :
    Tendsto (fun n => (lawAverage m n : Measure (B × Z)) A) atTop (𝓝 0) := by
  apply converge_by_extraction
  intro v hv
  obtain ⟨s,π,_,hf,hu,he⟩ := average_invariant_subsequence hU hm hstep hv
  have hz := h π (congrArg ProbabilityMeasure.toMeasure hf)
    ⟨hU.measurable,congrArg ProbabilityMeasure.toMeasure hu⟩
  exact ⟨s,tendsto_of_le_liminf_of_limsup_le bot_le
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto he hA).trans hz.le)⟩

theorem InvariantNull.escape_mean (h : InvariantNull ρ U A) (hU : Continuous U) (hA : IsClosed A)
    (hm : ∀ n, (m n).map Prod.fst = ρ) (hstep : ∀ n, (m n).map U = m (n+1)) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range (n+1), (m i : Measure (B × Z)).real A)/(↑(n+1):ℝ))
      atTop (𝓝 0) := by
  have he := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h.escape hU hA hm hstep)
  simp only [Function.comp_def,ENNReal.toReal_zero,← Measure.real_def,lawAverage_real] at he
  exact he

theorem InvariantNull.orbit_mean {T : B → B}
    (h : InvariantNull ρ U A) (hU : Continuous U) (hA : IsClosed A)
    (hT : MeasurePreserving T (ρ : Measure B) (ρ : Measure B))
    (hproj : ∀ p, (U p).1 = T p.1)
    {π : ProbabilityMeasure (B × Z)} (hπ : π.map Prod.fst = ρ) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range (n+1), (π : Measure (B × Z)).real (U^[i] ⁻¹' A))/(↑(n+1):ℝ))
      atTop (𝓝 0) := by
  let m (n : ℕ) := π.map (U^[n])
  have hm (n : ℕ) : (m n).map Prod.fst = ρ := orbit_fixed_marginal hT hU hproj hπ n
  have hs (n : ℕ) : (m n).map U = m (n+1) := by
    unfold m
    rw [probability_map_comp _ (hU.measurable.iterate n) hU.measurable,Function.iterate_succ']
  have he := h.escape_mean hU hA hm hs
  simpa only [m,Measure.real_def,ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (hU.measurable.iterate _) hA.measurableSet] using he

omit [TopologicalSpace B] [PolishSpace B] [BorelSpace B] [MetricSpace Z]
    [CompactSpace Z] [BorelSpace Z] in
theorem InvariantNull.reverse {V : B × Z → B × Z} (h : InvariantNull ρ U A)
    (hU : Measurable U) (hUV : Function.LeftInverse U V) :
    InvariantNull ρ V A := by
  intro π hp hv
  apply h π hp
  have he : U ∘ V = id := funext hUV
  refine ⟨hU,?_⟩
  calc
    _ = ((π : Measure (B × Z)).map V).map U := congrArg (Measure.map U) hv.map_eq.symm
    _ = _ := by rw [Measure.map_map hU hv.measurable,he,Measure.map_id]

end Directions.BandGap.Lift
