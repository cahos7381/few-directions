module

public import Lift30.Ranks.ScoreInherited

/-! # Stationary extensions of a prescribed unmarked law -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Average
open Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths
namespace Lift30.Second

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {R : Readout K} {w : World K} {N : ℕ → ℕ} {τ : ℤ → ℝ} {C M : ℝ}
  {ν : ProbabilityMeasure (World K)}

def Typical (w : World K) (ν : ProbabilityMeasure (World K)) :=
  Tendsto (squareSample (flow K).time (flow K).space id w) atTop (𝓝 ν)

theorem typical_encoding {Ω : Type*} {P : Flow Ω} {m : Ω → K} {ω : Ω}
    (he : Tendsto (squareSample P.time P.space (encode P m) ω) atTop (𝓝 ν)) :
    Typical (encode P m ω) ν := by
  refine he.congr' (Eventually.of_forall ?_)
  intro n
  unfold squareSample
  congr 1
  funext q
  dsimp only [Function.comp_apply,atOffset,id]
  rw [encode_time,encode_space]

/-- Only these three assertions about the second marginal are needed to
invoke an affine-lift theorem for a stationary extension of the base law. -/
structure Extension (R : Readout K) (ν : ProbabilityMeasure (World K))
    (π : ProbabilityMeasure (Layer K M)) : Prop where
  stationary : (flow (K × Extra M)).Stationary (π:Measure (Layer K M))
  projection : (π:Measure (Layer K M)).map forget = (ν:Measure (World K))
  equations : ∀ᵐ x ∂(π:Measure (Layer K M)), Equations R x

def AffineInput (R : Readout K) (ν : ProbabilityMeasure (World K)) : Prop :=
  ∀ (M : ℝ) (π : ProbabilityMeasure (Layer K M)), Extension R ν π →
    ∀ᵐ x ∂(π:Measure (Layer K M)), Affine R x

theorem Packet.extension (P : Packet R w N τ C) (hw : Typical w ν) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ π : ProbabilityMeasure (Layer K (8*C)),
      Square.PathLimit (N ∘ φ) (P.state ∘ φ) π ∧ Extension R ν π := by
  obtain ⟨π,φ,hφ,hl⟩ := Square.path_subsequence N P.state
  have hN := P.grows.comp hφ.tendsto_atTop
  refine ⟨φ,hφ,π,hl,hl.stationary hN,?_,P.ae_equations hφ.tendsto_atTop hl⟩
  exact hl.projection hN (⟨forget,continuous_forget⟩:C(Layer K (8*C),World K))
    (P:=flow K) (f:=id) (ω:=w) (fun _ t a => (root_eq w t a).symm) hw

variable {π : ProbabilityMeasure (Layer K M)}

omit [CompactSpace K] [BorelSpace K] in
theorem Extension.transfer (h : Extension R ν π) {Q : World K → Prop}
    (hQ : ∀ᵐ x ∂(ν:Measure (World K)), Q x) :
    ∀ᵐ x ∂(π:Measure (Layer K M)), Q (forget x) := by
  rw [← h.projection] at hQ
  exact ae_of_ae_map (measurable_project measurable_fst).aemeasurable hQ

theorem measurable_lifted (i : ℤ) : Measurable (fun x : Layer K M => lifted x i) :=
  (continuous_lifted i).measurable

theorem measurable_clock (j : ℤ) : Measurable (fun x : Layer K M => clock x j) :=
  (continuous_s j 0).measurable.div (continuous_r j 0).measurable

omit [CompactSpace K] [BorelSpace K]

theorem Extension.transport (h : Extension R ν π) :
    ∀ᵐ x ∂(π:Measure (Layer K M)), ∀ j k i,
      lifted (shift (j,k) x) (rank x j i-k) = lifted x i :=
  h.equations.mono (fun _ he => he.lifted_shift)

theorem Extension.temporal (h : Extension R ν π) :
    ∀ᵐ x ∂(π:Measure (Layer K M)), ∀ j k t, clock (shift (j,k) x) t = clock x (j+t) :=
  h.equations.mono (fun _ he => he.clock_shift)

theorem Extension.crossings (h : Extension R ν π) (hb : ∀ᵐ w ∂(ν:Measure (World K)), Base R w) :
    ∀ᵐ x ∂(π:Measure (Layer K M)), ∀ j i l, swap x j i l →
      lifted x i-lifted x l = clock x j*(R.vel x i-R.vel x l) := by
  filter_upwards [h.equations,h.transfer hb] with x he hx
  exact fun _ _ _ hs => he.crossing hx hs

theorem Extension.calibrated (h : Extension R ν π) (hb : ∀ᵐ w ∂(ν:Measure (World K)), Base R w)
    (ha : AffineInput R ν) (B : ℝ) :
    ∀ᵐ x ∂(π:Measure (Layer K M)), CalibratedRow (R.score B x) := by
  filter_upwards [h.equations,h.transfer hb,ha M π h] with x he hx hy
  exact he.calibrated hx hy B

theorem Extension.bounded (h : Extension R ν π) (hb : ∀ᵐ w ∂(ν:Measure (World K)), Base R w)
    (B : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ᵐ x ∂(π:Measure (Layer K M)), ∀ i, |R.score B x i| ≤ D := by
  have hw := weight_pos B
  refine ⟨(|M|+1)/weight B,by positivity,?_⟩
  filter_upwards [h.transfer hb] with x hx
  intro i
  have hv : |R.vel x i| ≤ 1 := hx.bounded _
  have hr : |r x 0 0| ≤ 1 := by
    simpa only [r,abs_one] using abs_le.mpr (x.2 (0,0)).2.2.1.property
  have hs : |s x 0 0| ≤ 1 := by
    simpa only [s,abs_one] using abs_le.mpr (x.2 (0,0)).2.2.2.property
  have hz : |lifted x i| ≤ |M| := z_bound _ _ _
  have hm : 0 < max (r x 0 0) (weight B) := hw.trans_le (le_max_right _ _)
  rw [Readout.score,signal,abs_div,abs_of_pos hm,abs_mul]
  refine div_le_div₀ (by positivity) ?_ hw (le_max_right _ _)
  · apply (mul_le_of_le_one_left (abs_nonneg _) hv).trans
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hr).trans hz)
      ((mul_le_of_le_one_left (abs_nonneg _) hs).trans hv)

end Lift30.Second
