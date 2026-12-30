module

public import Lift30.Local.LocalConverges
public import Lift30.Local.LocalRankRelabel
public import Lift30.Local.LocalCoordinates
public import Lift30.Local.LocalSteps

/-! # The event of convergence of a row in a given completion is invariant -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Directions.LatticeGap Average Rank

namespace Spatial

theorem forward_invariant {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {U : Axis Ω} (hu : U.Preserves μ) {P : Ω → Prop} (hm : MeasurableSet {ω | P ω})
    (hp : ∀ᵐ ω ∂μ, P ω → P (U.pos ω)) (j : ℤ) :
    ∀ᵐ ω ∂μ, P (U.move j ω) ↔ P ω := by
  let A := {ω | P ω}
  have he : A =ᵐ[μ] U.pos ⁻¹' A :=
    ae_eq_of_ae_subset_of_measure_ge hp ((hu 1).measure_preimage hm.nullMeasurableSet).le
      hm.nullMeasurableSet (measure_ne_top _ _)
  have hstep : ∀ᵐ ω ∂μ, P (U.pos ω) ↔ P ω :=
    he.mono fun _ hx => hx.symm
  have hall : ∀ᵐ ω ∂μ, ∀ i, P (U.move i ω) ↔ P ω := by
    apply axis_ae_propagate (P:=fun ω i => P (U.move i ω) ↔ P ω) hu
    · exact Eventually.of_forall fun ω => by rw [U.zero]
    intro i
    filter_upwards [hstep] with ω hω
    rw [U.add,hω]
  exact hall.mono fun _ h => h j

variable {K E : Type*} [Field K] [NormedField E] [MeasurableSpace E] [BorelSpace E]
  [ProperSpace E]

def ConvergesAt (Q : ℤ → K × K) (φ : K →+* E) :=
  ∃ ν : ProbabilityMeasure (E × E),
    Tendsto (rankLaw (fun i => (φ (Q i).1,φ (Q i).2))) atTop (𝓝 ν)

end Spatial

open Spatial

namespace LocalCoordinates

variable {K Ω E : Type*} [Field K] [Countable K] [MeasurableSpace Ω]
  [NormedField E] [MeasurableSpace E] [BorelSpace E] [ProperSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Flow Ω}
  {Q D : Ω → ℤ → K × K} {g : Ω → Projective.Matrix K}

omit [IsProbabilityMeasure μ] [ProperSpace E] [BorelSpace E] in
theorem measurable_conjugate (hc : LocalCoordinates F μ Q D g) (φ : K →+* E) :
    Measurable (fun ω i => (φ (Q ω i).1,φ (Q ω i).2)) := by
  let _ : MeasurableSpace (K × K) := ⊤
  let _ : MeasurableSingletonClass (K × K) := ⟨fun _ => trivial⟩
  apply Measurable.of_eval
  intro i
  have h : Measurable (fun ω => Q ω i) := measurable_to_countable' (hc.q_sets i)
  exact (measurable_of_countable (fun p : K × K => (φ p.1,φ p.2))).comp h

omit [IsProbabilityMeasure μ] [Countable K] in
theorem spatial_convergence (hc : LocalCoordinates F μ Q D g) (φ : K →+* E) (k : ℤ) :
    ∀ᵐ ω ∂μ, ConvergesAt (Q ω) φ → ConvergesAt (Q (F.space.move k ω)) φ := by
  filter_upwards [hc.spatial k] with ω hω
  obtain ⟨c,_,he⟩ := hω.2.2
  rintro ⟨ν,ht⟩
  let f := fun x : E × E => (φ c*(x.1-φ (Q ω k).1),φ c*(x.2-φ (Q ω k).2))
  have hf : Continuous f := (continuous_const.mul (continuous_fst.sub continuous_const)).prodMk
    (continuous_const.mul (continuous_snd.sub continuous_const))
  refine ⟨ν.map f,rank_map_relabel ht hf (Equiv.subRight k) (C:=|k|) ?_ ?_⟩
  · intro i
    change |i-k-i| ≤ |k|
    rw [show i-k-i = -k by omega,abs_neg]
  intro i
  simp only [Equiv.subRight_apply,he,sub_add_cancel,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,
    Prod.snd_sub,smul_eq_mul,map_mul,map_sub,f]

omit [IsProbabilityMeasure μ] [Countable K] in
theorem temporal_convergence (hc : LocalCoordinates F μ Q D g) (φ : K →+* E) :
    ∀ᵐ ω ∂μ, ConvergesAt (Q ω) φ → ConvergesAt (Q (F.time.pos ω)) φ := by
  filter_upwards [hc.temporal] with ω hω
  obtain ⟨c,b,_,he⟩ := hω.2
  rintro ⟨ν,ht⟩
  let f := fun x : E × E =>
    (φ c*(φ (g ω).val.1.1*x.1+φ (g ω).val.1.2*x.2)+φ b.1,
      φ c*(φ (g ω).val.2.1*x.1+φ (g ω).val.2.2*x.2)+φ b.2)
  have hf : Continuous f := by
    unfold f
    fun_prop
  refine ⟨ν.map f,rank_map_relabel ht hf (Equiv.ofBijective _ (F.bij ω 1))
    (F.local_step ω) ?_⟩
  intro i
  simp only [Equiv.ofBijective_apply,he,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,Projective.act,map_mul,map_add,f]

theorem converges_event (hs : F.Stationary μ) (hc : LocalCoordinates F μ Q D g) (φ : K →+* E) :
    MeasurableSet {ω | ConvergesAt (Q ω) φ} ∧
    ∀ t k, ∀ᵐ ω ∂μ, ConvergesAt (Q (F.root ω t k)) φ ↔ ConvergesAt (Q ω) φ := by
  have hm : MeasurableSet {ω | ConvergesAt (Q ω) φ} :=
    measurable_converges.preimage (hc.measurable_conjugate φ)
  refine ⟨hm,?_⟩
  intro t k
  have ht := forward_invariant hs.time hm (hc.temporal_convergence φ) t
  have hk := forward_invariant hs.space hm (hc.spatial_convergence φ 1) k
  filter_upwards [ht,(hs.time t).quasiMeasurePreserving.ae hk] with ω hω hx
  exact hx.trans hω

end LocalCoordinates
end Directions.BandGap.Lift
