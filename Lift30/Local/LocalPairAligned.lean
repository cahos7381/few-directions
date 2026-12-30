module

public import Lift30.Local.LocalPairRegular

/-! # The two coordinate systems differ by a nonsingular affine map -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Rank

attribute [local instance] pointMetric pointMeasurable pointBorel

namespace Spatial

variable {E : Type*} [NormedField E]

def evalChart (p : Joint E) (i : ℤ) : E :=
  unpoint (p.2 0)+(unpoint (p.2 1)-unpoint (p.2 0))*p.1 i

def errorSet (E : Type*) [NormedField E] (i : ℤ) : Set (Joint E) :=
  {p | p.2 0 ≠ OnePoint.infty ∧ p.2 1 ≠ OnePoint.infty ∧ p.2 i ≠ OnePoint.some (evalChart p i)}

variable [ProperSpace E]

theorem open_errorSet (i : ℤ) : IsOpen (errorSet E i) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨h₀,h₁,hi⟩
  have hw (k : ℤ) : ContinuousAt (fun q : Joint E => q.2 k) p :=
    ((continuous_apply k).comp continuous_snd).continuousAt
  have hv : ContinuousAt (fun q : Joint E => q.1 i) p :=
    ((continuous_apply i).comp continuous_fst).continuousAt
  have hc := (continuousAt_unpoint h₀).comp (f:=fun q : Joint E => q.2 0) (hw 0)
  have hd := (continuousAt_unpoint h₁).comp (f:=fun q : Joint E => q.2 1) (hw 1)
  have hu : ContinuousAt (fun q : Joint E => OnePoint.some (evalChart q i)) p :=
    OnePoint.continuous_coe.continuousAt.comp (hc.add ((hd.sub hc).mul hv))
  have he : ∀ᶠ q in 𝓝 p, q.2 i ≠ OnePoint.some (evalChart q i) :=
    ((hw i).prodMk_nhds hu).eventually (isClosed_diagonal.isOpen_compl.eventually_mem hi)
  exact ((hw 0).eventually_ne h₀).and (((hw 1).eventually_ne h₁).and he)

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
   {F : Flow Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → ℤ → E}

theorem pair_error_zero (hV : LocalHorizontal F μ V) (hs : F.Stationary μ)
    (hnorm : ∀ᵐ ω ∂μ, V ω 0=0 ∧ V ω 1=1) (i : ℤ) (n : ℕ) :
    (pairLaw F μ V n : Measure (Joint E)) (errorSet E i) = 0 := by
  change μ.map (atIndex F V n) (errorSet E i) = 0
  rw [Measure.map_apply (measurable_atIndex hV hs n) (open_errorSet i).measurableSet,
    measure_eq_zero_iff_ae_notMem]
  filter_upwards [hV.shift 0 n,(hs.space n).quasiMeasurePreserving.ae hnorm]
    with ω hx hω
  obtain ⟨a,b,ha,he⟩ := hx
  simp only [Flow.root,F.time.zero,F.relabel_apply,F.initial] at he
  have hw (k : ℤ) : V (F.space.move n ω) k = a*V ω (k+n)+b := by
    simpa only [add_sub_cancel_right] using he (k+n)
  have h₀ := hw 0
  have h₁ := hw 1
  rw [hω.1] at h₀
  rw [hω.2] at h₁
  have hd : a*(V ω (1+n)-V ω (0+n)) = 1 := by
    rw [mul_sub,← add_sub_add_right_eq_sub _ _ b,← h₁,← h₀,sub_zero]
  intro h
  apply h.2.2
  simp only [atIndex,evalChart,unpoint_some]
  congr 1
  apply mul_left_cancel₀ ha
  rw [mul_add,← mul_assoc,hd,one_mul,hw]
  rw [add_comm _ (a*V ω (i+n)+b),add_assoc,add_comm b,← h₀,add_zero]

theorem pair_aligned (hV : LocalHorizontal F μ V) (hs : F.Stationary μ)
    (hnorm : ∀ᵐ ω ∂μ, V ω 0=0 ∧ V ω 1=1)
    (htail : ∀ᵐ ω ∂μ, AxisTail (fun i => ‖V ω i‖))
    {s : ℕ → ℕ} {π : ProbabilityMeasure (Joint E)} (hφ : StrictMono s)
    (ht : Tendsto (lawAverage (pairLaw F μ V) ∘ s) atTop (𝓝 π)) :
    ∀ᵐ p ∂(π : Measure (Joint E)), ∃ a b : E, a ≠ 0 ∧
      ∀ i, unpoint (p.2 i) = a*p.1 i+b := by
  have hz (i : ℤ) : ∀ᵐ p ∂(π : Measure (Joint E)), p ∉ errorSet E i := by
    rw [← measure_eq_zero_iff_ae_notMem,← measureReal_eq_zero_iff]
    refine le_antisymm (open_limit_le ht (open_errorSet i) le_rfl ?_) measureReal_nonneg
    apply Eventually.of_forall
    intro n
    apply le_of_eq
    rw [measureReal_eq_zero_iff,Function.comp_apply,lawAverage_apply]
    simp only [pair_error_zero hV hs hnorm i,sum_const_zero,mul_zero]
  filter_upwards [pair_regular hV hs hnorm htail hφ ht,ae_all_iff.mpr hz] with p hp hx
  refine ⟨unpoint (p.2 1)-unpoint (p.2 0),unpoint (p.2 0),sub_ne_zero.mpr hp.2.2,?_⟩
  intro i
  have he : p.2 i = OnePoint.some (evalChart p i) :=
    by_contra fun hn => hx i ⟨hp.1,hp.2.1,hn⟩
  rw [he,unpoint_some,evalChart,add_comm]

end Spatial
end Directions.BandGap.Lift
