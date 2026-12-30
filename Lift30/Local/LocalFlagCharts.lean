/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalSkewAxis
public import Lift30.Local.LocalFlagAvoid
public import Lift30.Local.LocalSpecialize
public import Lift30.Local.LocalPoleMeasurable

/-!
# A stationary pole avoiding every realized direction
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Function
open scoped Classical

namespace Directions.BandGap.Lift

open Rank Projective
attribute [local instance] pointMetric pointMeasurable pointBorel

variable {Ω K E : Type} [MeasurableSpace Ω] [Field K] [Countable K] [NormedField E]
    [ProperSpace E] {φ : K →+* E} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Flow Ω} {P : Ω → Profile} {Q D : Ω → ℤ → K × K}
    {g g' : Ω → Projective.Matrix K}
    {ray : K × K → OnePoint E} {f : Projective.Matrix K → OnePoint E → OnePoint E}

theorem LocalAction.flag_avoid (ha : LocalAction φ ray f)
    (hp : LocalRowLaw F μ P) (hc : LocalCoordinates F μ Q D g)
    (hg : g' =ᵐ[μ] g) {ν : Measure (Ω × OnePoint E)} [IsProbabilityMeasure ν]
    (hν : MeasurePreserving Prod.fst ν μ)
    (ht : MeasurePreserving (skewStep F.time.pos (f ∘ g')) ν ν) :
    ∀ᵐ p ∂ν, ∀ j, ray (D p.1 j) ≠ p.2 := by
  let A := fun j => {ω | active (P ω) j}
  let d := fun ω j => ray (D ω j)
  have hd (j : ℤ) : Measurable (fun ω => d ω j) :=
    Pole.measurable_read (hc.d_sets j) ray
  have he (j : ℤ) : ∀ᵐ ω ∂μ, (F.time.pos ω ∈ A j ↔ ω ∈ A (j+1)) ∧
      (ω ∈ A (j+1) → d (F.time.pos ω) j = f (g' ω) (d ω (j+1))) := by
    filter_upwards [hp.shift 1 0,hg,hc.temporal,hc.nonzero,
      (hp.stationary.time 1).quasiMeasurePreserving.ae hc.nonzero] with ω hs hh hw hn hn'
    simp only [Flow.root,F.space.zero] at hs
    rw [add_comm j 1,hh]
    refine ⟨hs.labels _,fun _ => ?_⟩
    exact ((ha.parallel _ _ (hn' _) ((act_ne ..).mpr (hn _))).mpr (hw.1 j)).trans
      (ha.equivariant _ _ (hn _))
  have hf : ∀ᵐ ω ∂μ, ∀ z, {j | ω ∈ A j ∧ d ω j = z}.Finite := by
    filter_upwards [hp.contacts,hc.fibers,hc.nonzero] with ω hs hu hn z
    apply hu {j | ω ∈ A j ∧ d ω j = z} (fun j hj => (hs j).mp hj.1)
    rintro i ⟨_,hdi⟩ j ⟨_,hdj⟩
    exact (ha.parallel _ _ (hn i) (hn j)).mp (hdi.trans hdj.symm)
  have h := stationary_flag_avoids (A:=A) (D:=d) hν ht
    (Eventually.of_forall fun ω => (ha.bijective _).injective)
    (active_set hp.source) hd he hf
  filter_upwards [h,hν.quasiMeasurePreserving.ae hc.total,
    hν.quasiMeasurePreserving.ae hp.contacts] with p hw hh hs j
  obtain ⟨k,i,l,hk,he'⟩ := hh j
  rw [he']
  exact hw k ((hs _).mpr ⟨i,l,hk⟩)

variable [MeasurableSpace E] [BorelSpace E]

theorem flag_cover (ch : LocalCharts) (hp : LocalRowLaw F μ P)
    (hc : LocalCoordinates F μ Q D g) (φ : K →+* E) :
    ∃ (G : Flow (Ω × OnePoint E)) (ν : ProbabilityMeasure (Ω × OnePoint E)),
      LocalCover F G μ (ν : Measure (Ω × OnePoint E)) ∧
      MeasurePreserving Prod.fst (ν : Measure (Ω × OnePoint E)) μ ∧
      ∃ V Y S, LocalChartData G (ν : Measure (Ω × OnePoint E))
        (P ∘ Prod.fst) (Q ∘ Prod.fst) (D ∘ Prod.fst) φ V Y S := by
  obtain ⟨r,f,hf,hdata⟩ := ch φ
  let : TopologicalSpace (Projective.Matrix K) := ⊥
  let : DiscreteTopology (Projective.Matrix K) := ⟨rfl⟩
  let : MeasurableSpace (Projective.Matrix K) := borel _
  let : BorelSpace (Projective.Matrix K) := ⟨rfl⟩
  have hm : Measurable g := Pole.measurable_read hc.g_sets id
  obtain ⟨g',hm',hi,hg⟩ := space_version hp.stationary hm
    (fun k => (hc.spatial k).mono fun _ hw => hw.2.1) unitMatrix
  let e := fun a => Equiv.ofBijective (f a) (hf.bijective a)
  let u := fun a => (e a).symm
  have hu (a) : Continuous (u a) :=
    (Continuous.homeoOfEquivCompactToT2 (f:=e a) (hf.continuous a)).symm.continuous
  obtain ⟨G,ν,hG,hν,ht,hs⟩ := skew_cover hp.stationary hm' hi
    (continuous_discrete_action hf.continuous) (continuous_discrete_action hu).measurable
    (fun a z => (e a).apply_symm_apply z) (fun a z => (e a).symm_apply_apply z)
  have hT := hG.stationary.time 1
  change MeasurePreserving G.time.pos _ _ at hT
  rw [ht] at hT
  refine ⟨G,ν,hG,hν,hdata (hG.row hp) (hG.coordinates hc) measurable_snd ?_ ?_
    (hf.flag_avoid hp hc hg hν hT)⟩
  · intro k
    rw [hs]
    exact Eventually.of_forall fun _ => rfl
  rw [ht]
  filter_upwards [hν.quasiMeasurePreserving.ae hg] with p hw
  exact congrArg (fun m => f m p.2) hw

end Directions.BandGap.Lift
