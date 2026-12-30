module

public import Lift30.Local.LocalSecondChart
public import Lift30.Local.LocalStabilize
public import Lift30.Local.LocalConvergesEvent
public import Lift30.Local.LocalRestriction

/-! # Two independent horizontal coordinates imply convergence in the given chart -/

@[expose] public section
noncomputable section
open Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Rank Average Spatial Directions.LatticeGap

variable {Ω K E : Type} [MeasurableSpace Ω] [Field K] [NormedField E]
    [MeasurableSpace E] [ProperSpace E] [BorelSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Flow Ω} {P : Ω → Profile}
    {Q D : Ω → ℤ → K × K} {φ : K →+* E} {V W Y S : Ω → ℤ → E}

theorem StableHorizontal.joint_law (hv : StableHorizontal F μ V)
    (hw : StableHorizontal F μ W) (hs : F.Stationary μ) :
    ∀ᵐ ω ∂μ, ∃ η : ProbabilityMeasure (E × E),
      Tendsto (rankLaw (fun i => (V ω i,W ω i))) atTop (𝓝 η) := by
  let f := fun ω => (V ω 0,W ω 0)
  have hf : Measurable f := (hv.measurable 0).prodMk (hw.measurable 0)
  obtain ⟨η,hη⟩ := spatial_law hs.space hf
  have he (i : ℤ) : ∀ᵐ ω ∂μ, (V ω i,W ω i) = f (F.space.move i ω) := by
    filter_upwards [hv.shift 0 i,hw.shift 0 i] with ω h₁ h₂
    have h₃ := h₁ i
    have h₄ := h₂ i
    simp only [Flow.root,F.time.zero,F.relabel_apply,F.initial,sub_self] at h₃ h₄
    exact Prod.ext h₃.symm h₄.symm
  filter_upwards [hη.convergence,ae_all_iff.mpr he] with ω ht hh
  exact ⟨η ω,ht.centered hh⟩

theorem LocalChartData.second_converges (hd : LocalChartData F μ P Q D φ V Y S)
    (hp : LocalRowLaw F μ P) (hv : StableHorizontal F μ V) {c : Ω → E}
    (hw : LocalHorizontal F μ (fun ω i => Y ω i-c ω*V ω i)) :
    ∀ᵐ ω ∂μ, ConvergesAt (Q ω) φ := by
  obtain ⟨ν,a,b,hcover,hp',hw',_,_,ha⟩ := hw.stabilize hp
  have hj := (hcover.stable hv).joint_law hw' hcover.stationary
  apply descend_fst hp'
  filter_upwards [hj,ha,hcover.projection.ae hd.affine] with p ht he hf
  obtain ⟨η,hη⟩ := ht
  obtain ⟨d,e,r,g,h,s,hq⟩ := hf
  let y := fun z : E × E => (a p)⁻¹*(z.2-b p)+c p.1*z.1
  let T := fun z : E × E => (d*z.1+e*y z+r,g*z.1+h*y z+s)
  have hT : Continuous T := by unfold T y; fun_prop
  have hy (i : ℤ) : y (V p.1 i,p.2 i) = Y p.1 i := by
    simp only [y,he.2,add_sub_cancel_right,inv_mul_cancel_left₀ he.1,sub_add_cancel]
  refine ⟨η.map T,rank_map_relabel hη hT (Equiv.refl ℤ) (C:=0) (by simp) ?_⟩
  intro i
  simpa only [Equiv.refl_apply,T,Function.comp_apply,hy] using hq i

end Directions.BandGap.Lift
