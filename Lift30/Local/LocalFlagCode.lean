module

public import Lift30.Local.LocalPullExtension
public import Lift30.Local.LocalOrbit
/-!
# Coding measurable cocycles by the two-sided shift

The alphabet can be countable discrete for projective changes of frame
over a fixed number field. Continuous parameter groups are also allowed.
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace Directions.BandGap.Lift

variable {Ω G Z : Type*} {T S R : Ω → Ω}

theorem orbitPoint_commute (hST : Function.LeftInverse S T) (hTS : Function.LeftInverse T S)
    (hRT : Function.Commute R T) (ω : Ω) (i : ℤ) :
    orbitPoint T S (R ω) i = R (orbitPoint T S ω i) := by
  have hRS : Function.Commute R S := by
    intro x
    apply hST.injective
    rw [hRT.symm,hTS,hTS]
  unfold orbitPoint
  split
  · exact ((hRT.iterate_right _) ω).symm
  exact ((hRS.iterate_right _) ω).symm

def stepCode (T S : Ω → Ω) (g : Ω → G) (ω : Ω) (i : ℤ) : G :=
  g (orbitPoint T S ω i)

def shiftCode (d : ℤ) (x : ℤ → G) (i : ℤ) : G := x (i+d)

theorem continuous_shiftCode [TopologicalSpace G] (d : ℤ) :
    Continuous (shiftCode (G := G) d) :=
  continuous_pi fun _ => continuous_apply _

theorem shiftCode_inverse (d : ℤ) :
    Function.LeftInverse (shiftCode (G := G) (-d)) (shiftCode d) := by
  intro x
  ext i
  simp [shiftCode]

theorem stepCode_shift (hST : Function.LeftInverse S T) (hTS : Function.LeftInverse T S)
    (g : Ω → G) (ω : Ω) : stepCode T S g (T ω) = shiftCode 1 (stepCode T S g ω) := by
  ext i
  simp only [stepCode,shiftCode,orbitPoint_commute hST hTS (Function.Commute.refl T),
    orbitPoint_step hTS]

theorem continuous_discrete_action [TopologicalSpace G] [DiscreteTopology G] [TopologicalSpace Z]
    {φ : G → Z → Z} (hφ : ∀ x, Continuous (φ x)) :
    Continuous (Function.uncurry φ) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply ((hφ p.1).comp (continuous_snd (X := G))).continuousAt.congr_of_eventuallyEq
  have hi : ∀ᶠ q : G × Z in 𝓝 p, q.1 ∈ ({p.1} : Set G) :=
    continuous_fst.continuousAt ((isOpen_discrete _).mem_nhds (mem_singleton p.1))
  filter_upwards [hi] with q hq
  change q.1 = p.1 at hq
  exact congrArg (fun x => φ x q.2) hq

variable [MeasurableSpace Ω] [MeasurableSpace G] {μ : Measure Ω} {g : Ω → G}

theorem measurable_stepCode (hT : Measurable T) (hS : Measurable S) (hg : Measurable g) :
    Measurable (stepCode T S g) := by
  refine Measurable.of_eval fun i => hg.comp ?_
  by_cases hi : 0 ≤ i
  · simpa only [orbitPoint,ite_eq_left hi] using hT.iterate i.toNat
  simpa only [orbitPoint,ite_eq_right hi] using hS.iterate (-i).toNat

omit [MeasurableSpace G] in
theorem stepCode_invariant (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hST : Function.LeftInverse S T) (hTS : Function.LeftInverse T S)
    (hRT : Function.Commute R T) (hg : ∀ᵐ ω ∂μ, g (R ω) = g ω) :
    ∀ᵐ ω ∂μ, stepCode T S g (R ω) = stepCode T S g ω := by
  have he (i : ℤ) := (orbitPoint_preserving hT hS i).quasiMeasurePreserving.ae hg
  filter_upwards [ae_all_iff.mpr he] with ω hω
  ext i
  rw [stepCode,orbitPoint_commute hST hTS hRT]
  exact hω i

variable [TopologicalSpace G] [PolishSpace G] [BorelSpace G]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z]
    [IsProbabilityMeasure μ] {φ : G → Z → Z}

theorem flag_stationary_extension
    (hT : MeasurePreserving T μ μ) (hS : MeasurePreserving S μ μ)
    (hST : Function.LeftInverse S T) (hTS : Function.LeftInverse T S)
    (hR : MeasurePreserving R μ μ) (hRT : Function.Commute R T)
    (hg : Measurable g) (hRg : ∀ᵐ ω ∂μ, g (R ω) = g ω)
    (hφ : Continuous (Function.uncurry φ)) :
    ∃ ν : ProbabilityMeasure (Ω × Z), MeasurePreserving Prod.fst (ν : Measure (Ω × Z)) μ ∧
      MeasurePreserving (skewStep T (φ ∘ g)) (ν : Measure (Ω × Z)) (ν : Measure (Ω × Z)) ∧
      MeasurePreserving (skewStep R (fun _ => id)) (ν : Measure (Ω × Z)) (ν : Measure (Ω × Z)) := by
  let ψ : (ℤ → G) → Z → Z := fun b => φ (b 0)
  have hc : Continuous (fun p : (ℤ → G) × Z => (p.1 0,p.2)) :=
    ((continuous_apply (0 : ℤ)).comp continuous_fst).prodMk continuous_snd
  have hm : Continuous (Function.uncurry ψ) := hφ.comp hc
  have he : ψ ∘ stepCode T S g = φ ∘ g := by
    funext ω
    simp [ψ,stepCode,orbitPoint]
  have hh := coded_stationary_extension (measurable_stepCode hT.measurable hS.measurable hg)
    hT hR (ae_of_all _ (stepCode_shift hST hTS g))
    (stepCode_invariant hT hS hST hTS hRT hRg) (continuous_shiftCode 1)
    (continuous_shiftCode _).measurable (shiftCode_inverse 1) hm
  rwa [he] at hh

end Directions.BandGap.Lift
