/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalFiber
public import Lift30.Local.LocalAffinePoint

/-!
# Two-sided occupation in an affine clock
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Average

attribute [local instance] pointMetric pointMeasurable pointBorel

variable {Ω G Z : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Axis Ω} {R : Ω → Ω}
    [TopologicalSpace G] [MeasurableSpace G] [PolishSpace G] [BorelSpace G]
    [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Nonempty Z]
    {g : Ω → G} {D : Ω → ℤ → Z} {φ ψ : G → Z → Z} {A : Set Z}

theorem FiberNull.mean (h : FiberNull μ T.pos R (φ ∘ g) A)
    (hA : IsClosed A) (hT : T.Preserves μ) (hR : MeasurePreserving R μ μ)
    (hRT : Function.Commute R T.pos) (hg : Measurable g) (hr : ∀ᵐ ω ∂μ, g (R ω) = g ω)
    (hφ : Continuous (Function.uncurry φ)) (hψ : Continuous (Function.uncurry ψ))
    (hp : ∀ x, Function.LeftInverse (φ x) (ψ x))
    (hq : ∀ x, Function.LeftInverse (ψ x) (φ x))
    (hD : ∀ i, Measurable (fun ω => D ω i))
    (he : ∀ i, ∀ᵐ ω ∂μ, φ (g ω) (D ω i) = D (T.pos ω) (i-1)) :
    Tendsto (fun n => axisMean 1 n (fun i => μ.real {ω | D ω i ∈ A})) atTop (𝓝 0) := by
  let b := stepCode T.pos T.neg g
  let f (x : ℤ → G) := φ (x 0)
  let k (x : ℤ → G) := ψ (x (-1))
  have hf : Continuous (Function.uncurry f) :=
    hφ.comp (show Continuous (fun p : (ℤ → G) × Z => (p.1 0,p.2))
      from ((continuous_apply (0:ℤ)).comp continuous_fst).prodMk continuous_snd)
  have hk : Continuous (Function.uncurry k) :=
    hψ.comp (show Continuous (fun p : (ℤ → G) × Z => (p.1 (-1),p.2))
      from ((continuous_apply (-1:ℤ)).comp continuous_fst).prodMk continuous_snd)
  have heq (ω : Ω) : f (b ω) = φ (g ω) := by simp [b,f,stepCode,orbitPoint]
  have hh : FiberNull μ T.pos R (f ∘ b) A := by
    rwa [show f ∘ b = φ ∘ g from funext heq]
  refine hh.coded_mean hA (measurable_stepCode (hT 1).measurable (hT (-1)).measurable hg)
    (hT 1) hR (ae_of_all _ (stepCode_shift T.inverse T.inverse' g))
    (stepCode_invariant (hT 1) (hT (-1)) T.inverse T.inverse' hRT hr)
    (continuous_shiftCode 1) (continuous_shiftCode _).measurable (shiftCode_inverse 1) hf
    (V := skewStep (shiftCode (-1)) k)
    (((continuous_shiftCode _).comp continuous_fst).prodMk hk) ?_ ?_ hD ?_
  · rintro ⟨x,z⟩
    apply Prod.ext
    · ext i
      simp [skewStep,shiftCode]
    simp [skewStep,shiftCode,f,k,hp _ _]
  · rintro ⟨x,z⟩
    apply Prod.ext
    · ext i
      simp [skewStep,shiftCode]
    simp [skewStep,shiftCode,f,k,hq _ _]
  intro i
  filter_upwards [he i] with ω hω
  exact (congrFun (heq ω) _).trans hω

variable {E : Type*} [NormedField E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
    {S : Ω → ℤ → E} {a b : Ω → E}

def chartShift (a b : E) := pointAffine a⁻¹ (-(a⁻¹*b))

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem chartShift_left {a : E} (ha : a ≠ 0) (b : E) :
    Function.LeftInverse (chartShift a b) (pointAffine a b) := by
  intro z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    simp only [chartShift,pointAffine,OnePoint.map_some,OnePoint.some_eq_iff]
    field_simp
    ring

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem chartShift_right {a : E} (ha : a ≠ 0) (b : E) :
    Function.LeftInverse (pointAffine a b) (chartShift a b) := by
  intro z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    simp only [chartShift,pointAffine,OnePoint.map_some,OnePoint.some_eq_iff]
    field_simp
    ring

def finiteClock (E : Type*) [NormedField E] (q : ℝ) : Set (OnePoint E) :=
  OnePoint.some '' Metric.closedBall (0:E) q

omit [ProperSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem finiteClock_some {x : E} {q : ℝ} : OnePoint.some x ∈ finiteClock E q ↔ ‖x‖ ≤ q := by
  simp [finiteClock,Metric.mem_closedBall]

theorem FiberNull.affine_mean (hT : T.Preserves μ) (hR : MeasurePreserving R μ μ)
    (hRT : Function.Commute R T.pos) (ha : Measurable a) (hb : Measurable b)
    (hne : ∀ ω, a ω ≠ 0) (hr : ∀ᵐ ω ∂μ, a (R ω) = a ω ∧ b (R ω) = b ω)
    (hm : ∀ i, Measurable (fun ω => S ω i))
    (he : ∀ i, ∀ᵐ ω ∂μ, S ω i = a ω*S (T.pos ω) (i-1)+b ω)
    {q : ℝ} (h : FiberNull μ T.pos R (fun ω => chartShift (a ω) (b ω)) (finiteClock E q)) :
    Tendsto (fun n => axisMean 1 n (fun i => μ.real {ω | ‖S ω i‖ ≤ q})) atTop (𝓝 0) := by
  let G := {p : E × E // p.1 ≠ 0}
  let : PolishSpace G := (isOpen_ne_fun continuous_fst continuous_const).polishSpace
  let g (ω : Ω) : G := ⟨(a ω,b ω),hne ω⟩
  let f (p : G) := chartShift p.val.1 p.val.2
  let k (p : G) := pointAffine p.val.1 p.val.2
  have hg : Measurable g := (ha.prodMk hb).subtype_mk
  have hr' : ∀ᵐ ω ∂μ, g (R ω) = g ω := hr.mono fun _ hh => Subtype.ext (Prod.ext hh.1 hh.2)
  have ha' : Continuous (fun p : G × OnePoint E => p.1.val.1) :=
    (continuous_subtypeVal.comp continuous_fst).fst
  have hb' : Continuous (fun p : G × OnePoint E => p.1.val.2) :=
    (continuous_subtypeVal.comp continuous_fst).snd
  have hi := ha'.inv₀ (fun x => x.1.property)
  have hf : Continuous (Function.uncurry f) :=
    continuous_pointAffine hi (hi.mul hb').neg continuous_snd
      (fun p => inv_ne_zero p.1.property)
  have hk : Continuous (Function.uncurry k) :=
    continuous_pointAffine ha' hb' continuous_snd (fun p => p.1.property)
  have hp : FiberNull μ T.pos R (f ∘ g) (finiteClock E q) := h
  have hz := hp.mean (OnePoint.isClosed_image_coe.mpr
      ⟨Metric.isClosed_closedBall,isCompact_closedBall _ _⟩)
    hT hR hRT hg hr' hf hk (fun p => chartShift_left p.property _)
    (fun p => chartShift_right p.property _)
    (D := fun ω i => OnePoint.some (S ω i))
    (fun i => OnePoint.continuous_coe.measurable.comp (hm i))
    (fun i => (he i).mono fun ω hω => by
      rw [hω]
      exact chartShift_left (hne ω) (b ω) (OnePoint.some (S (T.pos ω) (i-1))))
  simpa only [finiteClock_some] using hz

end Directions.BandGap.Lift
