module

public import Lift30.Local.LocalRankDecode
public import Lift30.Local.LocalFlagCode
public import Lift30.Local.LocalSpaceTails
public import Lift30.Local.LocalCollapse

/-! # A joining of the current chart with the translated original chart

The first marginal is fixed, the second evolves by translation of a
two-sided sequence in the one-point compactification. No topology on
the original sample space is needed. -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Rank Average

attribute [local instance] pointMetric pointMeasurable pointBorel

namespace Spatial

def shiftAxis (Y : Type*) : Axis (ℤ → Y) where
  move := shiftCode
  zero x := by ext i; simp [shiftCode]
  add i j x := by ext k; simp [shiftCode,add_assoc]

theorem axis_preserves {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {U : Axis X} (hp : MeasurePreserving U.pos ν ν) (hm : Measurable U.neg) :
    U.Preserves ν := by
  have hn : MeasurePreserving U.neg ν ν := by
    refine ⟨hm,?_⟩
    calc
      ν.map U.neg = (ν.map U.pos).map U.neg := congrArg (Measure.map U.neg) hp.map_eq.symm
      _ = ν := by rw [Measure.map_map hm hp.measurable,U.inverse.id,Measure.map_id]
  intro j
  cases j with
  | ofNat n =>
    change MeasurePreserving (U.move (n:ℤ)) ν ν
    rw [funext (U.nat_move n)]
    exact hp.iterate n
  | negSucc n =>
    rw [Int.negSucc_eq,← Nat.cast_succ,funext (U.neg_move (n+1))]
    exact hn.iterate (n+1)

theorem ae_first {B Z : Type*} [MeasurableSpace B] [MeasurableSpace Z]
    [StandardBorelSpace Z] [Nonempty Z] {π : ProbabilityMeasure (B × Z)} {P : B → Prop}
    (h : ∀ᵐ p ∂(π : Measure (B × Z)), P p.1) :
    ∀ᵐ v ∂(π.map Prod.fst : Measure B), P v := by
  let ρ : Measure (B × Z) := π
  have he := Measure.disintegrate ρ ρ.condKernel
  change ∀ᵐ p ∂ρ, P p.1 at h
  rw [← he] at h
  change ∀ᵐ v ∂ρ.fst, P v
  filter_upwards [Measure.ae_ae_of_ae_compProd h] with v hv
  obtain ⟨_,hh⟩ := hv.exists
  exact hh

theorem joint_subsequence {B Z : Type*}
    [TopologicalSpace B] [PolishSpace B] [MeasurableSpace B] [BorelSpace B]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {ρ : ProbabilityMeasure B} {m : ℕ → ProbabilityMeasure (B × Z)} {S : Z → Z}
    (hs : Continuous S) (hm : ∀ n, (m n).map Prod.fst = ρ)
    (hstep : ∀ n, ((m n).map Prod.snd).map S = (m (n+1)).map Prod.snd) :
    ∃ (s : ℕ → ℕ) (π : ProbabilityMeasure (B × Z)), StrictMono s ∧
      π.map Prod.fst = ρ ∧ (π.map Prod.snd).map S = π.map Prod.snd ∧
      Tendsto (lawAverage m ∘ s) atTop (𝓝 π) := by
  have hf (n : ℕ) : (lawAverage m n).map Prod.fst = ρ := by
    simp only [lawAverage_map _ _ measurable_fst,hm,lawAverage_const]
  obtain ⟨s,π,hφ,hπ,he⟩ := fixed_marginal_subsequence hf
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ he continuous_snd
  simp only [Function.comp_apply,lawAverage_map _ _ measurable_snd] at ht
  exact ⟨s,π,hφ,hπ,lawAverage_invariant hs hstep hφ.tendsto_atTop ht,he⟩

abbrev Joint (E : Type*) := (ℤ → E) × (ℤ → OnePoint E)

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedField E] [ProperSpace E]
   [MeasurableSpace E] [BorelSpace E] {F : Flow Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
   {V : Ω → ℤ → E}

def atIndex (F : Flow Ω) (V : Ω → ℤ → E) (n : ℕ) (ω : Ω) : Joint E :=
  (V (F.space.move n ω),fun k => OnePoint.some (V ω (k+n)))

def pairLaw (F : Flow Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Ω → ℤ → E) (n : ℕ) : ProbabilityMeasure (Joint E) :=
  ProbabilityMeasure.map (⟨μ,inferInstance⟩ : ProbabilityMeasure Ω) (atIndex F V n)

omit [IsProbabilityMeasure μ] [ProperSpace E] in
theorem measurable_atIndex (hV : LocalHorizontal F μ V) (hs : F.Stationary μ) (n : ℕ) :
    Measurable (atIndex F V n) :=
  ((Measurable.of_eval hV.measurable).comp (hs.space n).measurable).prodMk <|
    Measurable.of_eval fun k => OnePoint.continuous_coe.measurable.comp (hV.measurable (k+n))

theorem pair_subsequence (hV : LocalHorizontal F μ V) (hs : F.Stationary μ) :
    ∃ (s : ℕ → ℕ) (π : ProbabilityMeasure (Joint E)), StrictMono s ∧
      (π.map Prod.fst : Measure (ℤ → E)) = μ.map V ∧
      (π.map Prod.snd).map (shiftCode 1) = π.map Prod.snd ∧
      Tendsto (lawAverage (pairLaw F μ V) ∘ s) atTop (𝓝 π) := by
  let _ := TopologicalSpace.metrizableSpaceMetric (ℤ → OnePoint E)
  let ρ : ProbabilityMeasure Ω := ⟨μ,inferInstance⟩
  have hm (n : ℕ) : (pairLaw F μ V n).map Prod.fst = ρ.map V := by
    change (ρ.map (atIndex F V n)).map Prod.fst = ρ.map V
    rw [probability_map_comp _ (measurable_atIndex hV hs n) measurable_fst]
    apply ProbabilityMeasure.toMeasure_injective
    change μ.map (V ∘ F.space.move n) = μ.map V
    rw [← Measure.map_map (Measurable.of_eval hV.measurable) (hs.space n).measurable,
      (hs.space n).map_eq]
  have hstep (n : ℕ) : ((pairLaw F μ V n).map Prod.snd).map (shiftCode 1) =
      (pairLaw F μ V (n+1)).map Prod.snd := by
    change ((ρ.map (atIndex F V n)).map Prod.snd).map (shiftCode 1) =
      (ρ.map (atIndex F V (n+1))).map Prod.snd
    rw [probability_map_comp _ (measurable_atIndex hV hs n) measurable_snd,
      probability_map_comp _ (measurable_snd.comp (measurable_atIndex hV hs n))
        (continuous_shiftCode _).measurable,
      probability_map_comp _ (measurable_atIndex hV hs (n+1)) measurable_snd]
    congr 1
    funext ω k
    simp only [Function.comp_apply,atIndex,shiftCode,Nat.cast_succ]
    rw [show k+1+n = k+(n+1) by omega]
  obtain ⟨s,π,hφ,hπ,hσ,he⟩ := joint_subsequence (continuous_shiftCode 1) hm hstep
  exact ⟨s,π,hφ,congrArg Subtype.val hπ,hσ,he⟩

end Spatial
end Directions.BandGap.Lift
