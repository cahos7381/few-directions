/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalPullExtension
public import Lift30.Local.LocalRowLaw

/-!
# Restriction of stationary laws and descent of almost-sure statements
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace Directions.BandGap.Lift

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {μ : Measure Ω}
    {ν : Measure (Ω × Z)} {A : Set Ω}

theorem descend_fst [StandardBorelSpace Z] [Nonempty Z] [IsFiniteMeasure ν]
    (hp : MeasurePreserving Prod.fst ν μ) {P : Ω → Prop} (h : ∀ᵐ p ∂ν, P p.1) :
    ∀ᵐ ω ∂μ, P ω := by
  have he : ν.fst = μ := hp.map_eq
  have hd := Measure.disintegrate ν ν.condKernel
  have h' : ∀ᵐ p ∂(ν.fst ⊗ₘ ν.condKernel), P p.1 := by rwa [hd]
  rw [← he]
  filter_upwards [Measure.ae_ae_of_ae_compProd h'] with ω hω
  exact hω.exists.choose_spec

def onEvent (μ : Measure Ω) (A : Set Ω) : Measure Ω := (μ A)⁻¹ • μ.restrict A

theorem onEvent_probability [IsFiniteMeasure μ] (ha : μ A ≠ 0) :
    IsProbabilityMeasure (onEvent μ A) := by
  constructor
  rw [onEvent,smul_apply,Measure.restrict_apply_univ,smul_eq_mul,
    ENNReal.inv_mul_cancel ha (measure_ne_top _ _)]

theorem onEvent_ac (μ : Measure Ω) (A : Set Ω) : onEvent μ A ≪ μ := by
  intro s hs
  rw [onEvent,smul_apply,Measure.absolutelyContinuous_restrict hs,smul_zero]

theorem onEvent_mem (μ : Measure Ω) (hA : MeasurableSet A) :
    ∀ᵐ ω ∂onEvent μ A, ω ∈ A := by
  rw [ae_iff,onEvent,smul_apply]
  have hh := ae_iff.mp (ae_restrict_mem (μ := μ) hA)
  rw [hh,smul_zero]

theorem onEvent_preserving {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (hA : MeasurableSet A) (he : ∀ᵐ ω ∂μ, T ω ∈ A ↔ ω ∈ A) :
    MeasurePreserving T (onEvent μ A) (onEvent μ A) := by
  have hh : T ⁻¹' A =ᵐ[μ] A := he
  have hs := hT.restrict_preimage hA
  rw [Measure.restrict_congr_set hh] at hs
  exact hs.smul_measure _

variable {F : Rank.Flow Ω} {P : Ω → Rank.Profile}
    {E : Type*} [NormedField E] [MeasurableSpace E] {V : Ω → ℤ → E}

theorem LocalRowLaw.restrict (h : LocalRowLaw F μ P) (hA : MeasurableSet A)
    (he : ∀ t k, ∀ᵐ ω ∂μ, F.root ω t k ∈ A ↔ ω ∈ A) :
    LocalRowLaw F (onEvent μ A) P := by
  have h₀ : F.Stationary (onEvent μ A) := by
    refine ⟨fun t => onEvent_preserving (h.stationary.time t) hA ?_,
      fun k => onEvent_preserving (h.stationary.space k) hA ?_,h.stationary.ranks⟩
    · simpa only [Rank.Flow.root,F.space.zero] using he t 0
    simpa only [Rank.Flow.root,F.time.zero] using he 0 k
  have ha := onEvent_ac μ A
  obtain ⟨X,R,hp⟩ := h.represents
  refine ⟨h₀,ha.ae_le h.single,⟨X,R,?_,hp.ready,ha.ae_le hp.agrees,
    fun t k => ha.ae_le (hp.shifts t k)⟩,ha.ae_le h.input⟩
  refine ⟨hp.source.rank,hp.source.marks,hp.source.ratios,?_⟩
  rintro ⟨t,k⟩
  exact ⟨_,h₀.root t k,ha.ae_le ((hp.shifts t k).mono fun _ hω => ⟨_,hω⟩)⟩

theorem LocalHorizontal.ac {ρ : Measure Ω} (h : LocalHorizontal F μ V) (ha : ρ ≪ μ) :
    LocalHorizontal F ρ V :=
  ⟨h.measurable,ha.ae_le h.injective,fun t k => ha.ae_le (h.shift t k)⟩

end Directions.BandGap.Lift
