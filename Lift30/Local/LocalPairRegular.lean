module

public import Lift30.Local.LocalShiftJoint
public import Lift30.Local.LocalAffinePoint

/-! # Nondegeneracy of the two anchors after taking the limit -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Rank

attribute [local instance] pointMetric pointMeasurable pointBorel

namespace Spatial

theorem open_limit_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {m : ℕ → ProbabilityMeasure X} {π : ProbabilityMeasure X}
    (ht : Tendsto m atTop (𝓝 π)) {A : Set X} (hA : IsOpen A) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ᶠ n in atTop, (m n : Measure X).real A ≤ ε) :
    (π : Measure X).real A ≤ ε := by
  have hl : (π : Measure X) A ≤ ENNReal.ofReal ε := by
    refine (ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht hA).trans
      (liminf_le_of_le (h:=?_))
    intro b hb
    obtain ⟨n,hn,hn'⟩ := (h.and hb).exists
    refine hn'.trans ?_
    rw [← ofReal_measureReal (μ:=(m n : Measure X)) (s:=A)]
    exact ENNReal.ofReal_le_ofReal hn
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hl).trans_eq (ENNReal.toReal_ofReal hε)

variable {E : Type*} [NormedField E]

def frameSet (E : Type*) [NormedField E] (R : ℝ) : Set (Joint E) :=
  (fun p : Joint E => (p.2 0,p.2 1)) ⁻¹'
    ((fun x : E × E => (OnePoint.some x.1,OnePoint.some x.2)) ''
      {x : E × E | ‖x.1‖ ≤ R ∧ ‖x.2‖ ≤ R ∧ 1/R ≤ ‖x.2-x.1‖})

def Regular (p : Joint E) :=
  p.2 0 ≠ OnePoint.infty ∧ p.2 1 ≠ OnePoint.infty ∧ unpoint (p.2 1) ≠ unpoint (p.2 0)

theorem regular_of_frame {R : ℝ} (hR : 0 < R) {p : Joint E} (h : p ∈ frameSet E R) :
    Regular p := by
  obtain ⟨x,hx,he⟩ := h
  have h₀ : OnePoint.some x.1 = p.2 0 := congrArg Prod.fst he
  have h₁ : OnePoint.some x.2 = p.2 1 := congrArg Prod.snd he
  rw [Regular,← h₀,← h₁,unpoint_some,unpoint_some]
  exact ⟨OnePoint.coe_ne_infty _,OnePoint.coe_ne_infty _,
    sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hx.2.2))⟩

variable [ProperSpace E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem closed_frame (R : ℝ) : IsClosed (frameSet E R) := by
  have hc : IsCompact {x : E × E | ‖x.1‖ ≤ R ∧ ‖x.2‖ ≤ R ∧ 1/R ≤ ‖x.2-x.1‖} := by
    refine ((isCompact_closedBall (0:E) R).prod (isCompact_closedBall (0:E) R)).of_isClosed_subset
      ((isClosed_le continuous_fst.norm continuous_const).inter
        ((isClosed_le continuous_snd.norm continuous_const).inter
          (isClosed_le continuous_const (continuous_snd.sub continuous_fst).norm))) ?_
    rintro x ⟨ha,hb,_⟩
    simpa only [Set.mem_prod,Metric.mem_closedBall,dist_zero_right] using And.intro ha hb
  exact (hc.image ((OnePoint.continuous_coe.comp continuous_fst).prodMk
      (OnePoint.continuous_coe.comp continuous_snd))).isClosed.preimage
    (((continuous_apply 0).comp continuous_snd).prodMk ((continuous_apply 1).comp continuous_snd))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Flow Ω} {V : Ω → ℤ → E}

theorem frame_outside (hV : LocalHorizontal F μ V) (hs : F.Stationary μ) (R : ℝ) (n : ℕ) :
    (lawAverage (pairLaw F μ V) n : Measure (Joint E)).real (frameSet E R)ᶜ ≤
      axisMean 1 (n+1) (fun i => μ.real {ω | ¬ (‖V ω i‖ ≤ R ∧ ‖V ω (i+1)‖ ≤ R ∧
        1/R ≤ ‖V ω (i+1)-V ω i‖)}) := by
  let g := fun i => μ.real {ω | ¬ (‖V ω i‖ ≤ R ∧ ‖V ω (i+1)‖ ≤ R ∧
      1/R ≤ ‖V ω (i+1)-V ω i‖)}
  rw [lawAverage_real,axisMean]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (b := ∑ i ∈ range (n+1), g i) (sum_le_sum fun i _ => ?_) ?_
  · change (μ.map (atIndex F V i)).real (frameSet E R)ᶜ ≤ _
    rw [Measure.real,Measure.map_apply (measurable_atIndex hV hs i)
      (closed_frame R).measurableSet.compl]
    refine measureReal_mono ?_
    intro ω hw hx
    apply hw
    exact ⟨(V ω i,V ω (i+1)),hx,by simp [atIndex,add_comm]⟩
  rw [← sum_image (f:=g) (Nat.cast_injective (R:=ℤ)).injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => measureReal_nonneg)
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  simp only [intWindow,one_mul,mem_Icc]
  rw [mem_range] at hi
  omega

theorem pair_regular (hV : LocalHorizontal F μ V) (hs : F.Stationary μ)
    (hnorm : ∀ᵐ ω ∂μ, V ω 0=0 ∧ V ω 1=1)
    (htail : ∀ᵐ ω ∂μ, AxisTail (fun i => ‖V ω i‖))
    {s : ℕ → ℕ} {π : ProbabilityMeasure (Joint E)} (hφ : StrictMono s)
    (ht : Tendsto (lawAverage (pairLaw F μ V) ∘ s) atTop (𝓝 π)) :
    ∀ᵐ p ∂(π : Measure (Joint E)), Regular p := by
  let ν : Measure (Joint E) := π
  rw [ae_iff,← measureReal_eq_zero_iff]
  apply le_antisymm _ measureReal_nonneg
  by_contra! h
  let ε := ν.real {p | ¬ Regular p}/2
  have hε : 0 < ε := half_pos h
  obtain ⟨R,hR,hr⟩ := hV.space_tails hs hnorm htail ε hε
  have hle : ν.real (frameSet E R)ᶜ ≤ ε := by
    apply open_limit_le ht (closed_frame R).isOpen_compl hε.le
    filter_upwards [((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop).eventually hr] with n hn
    exact (frame_outside hV hs R (s n)).trans hn.le
  exact (not_le.mpr (half_lt_self h)) ((measureReal_mono
    (show {p | ¬ Regular p} ⊆ (frameSet E R)ᶜ from
      fun _ hp hm => hp (regular_of_frame hR hm))).trans hle)

end Spatial
end Directions.BandGap.Lift
