/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Local.LocalChartData
public import Lift30.Local.LocalPaired

/-!
# Transporting rows and local coordinates along stationary extensions
-/

@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory
namespace Directions.BandGap.Lift

open Rank Average

variable {Ω Z : Type*}

def rankExtension (F : Flow Ω) (T R : Axis (Ω × Z))
    (hc : T.Commutes R)
    (ht : ∀ i p, (T.move i p).1 = F.time.move i p.1)
    (hr : ∀ i p, (R.move i p).1 = F.space.move i p.1) : Flow (Ω × Z) where
  time := T
  space := R
  comm := hc
  rank p := F.rank p.1
  initial p := F.initial p.1
  local_step p := F.local_step p.1
  bij p := F.bij p.1
  spatial p k j i := by rw [hr,F.spatial]
  temporal p k j i := by rw [ht,F.temporal]

structure RankCover (F : Flow Ω) (G : Flow (Ω × Z)) : Prop where
  time : ∀ i p, (G.time.move i p).1 = F.time.move i p.1
  space : ∀ i p, (G.space.move i p).1 = F.space.move i p.1
  rank : ∀ p, G.rank p = F.rank p.1

variable {F : Flow Ω} {G : Flow (Ω × Z)}

theorem RankCover.root (h : RankCover F G) (p : Ω × Z) (t k : ℤ) :
    (G.root p t k).1 = F.root p.1 t k := by
  rw [Flow.root,h.space,h.time]
  rfl

theorem RankCover.relabel (h : RankCover F G) (p : Ω × Z) (t k : ℤ) :
    G.relabel p t k = F.relabel p.1 t k := by
  ext i
  rw [Flow.relabel_apply,Flow.relabel_apply,h.rank]

theorem RankCover.swap (h : RankCover F G) (p : Ω × Z) (j i l : ℤ) :
    G.Swap p j i l ↔ F.Swap p.1 j i l := by
  rw [Flow.Swap,h.rank]
  rfl

variable [MeasurableSpace Ω] [MeasurableSpace Z] {μ : Measure Ω} {ν : Measure (Ω × Z)}
    {P : Ω → Profile}

structure LocalCover (F : Flow Ω) (G : Flow (Ω × Z)) (μ : Measure Ω) (ν : Measure (Ω × Z)) :
    Prop extends RankCover F G where
  projection : QuasiMeasurePreserving Prod.fst ν μ
  stationary : G.Stationary ν

theorem RankCover.cover (h : RankCover F G) (hs : F.Stationary μ)
    (hp : QuasiMeasurePreserving Prod.fst ν μ)
    (ht : G.time.Preserves ν) (hr : G.space.Preserves ν) : LocalCover F G μ ν := by
  refine ⟨h,hp,ht,hr,?_⟩
  intro j i
  simp only [h.rank]
  exact (hs.ranks j i).comp measurable_fst

theorem LocalCover.row (h : LocalCover F G μ ν) (hp : LocalRowLaw F μ P) :
    LocalRowLaw G ν (P ∘ Prod.fst) := by
  obtain ⟨X,R,he⟩ := hp.represents
  have hs (t k : ℤ) : ∀ᵐ p ∂ν, (P p.1).Recenter
      (P (G.root p t k).1) (t,k) (G.relabel p t k) := by
    filter_upwards [h.projection.ae (he.shifts t k)] with p hω
    rw [h.root,h.relabel]
    exact hω
  refine ⟨h.stationary,?_,⟨X ∘ Prod.fst,R ∘ Prod.fst,?_,fun _ => he.ready _,?_,hs⟩,
    h.projection.ae hp.input⟩
  · filter_upwards [h.projection.ae hp.single] with p hm i j a b ha hb
    exact hm ((h.swap _ _ _ _).mp ha) ((h.swap _ _ _ _).mp hb)
  · refine ⟨fun i j => (he.source.rank i j).comp measurable_fst,
      fun i => (he.source.marks i).comp measurable_fst,
      fun i j => (he.source.ratios i j).comp measurable_fst,?_⟩
    rintro ⟨t,k⟩
    exact ⟨_,h.stationary.root t k,(hs t k).mono fun _ hω => ⟨_,hω⟩⟩
  filter_upwards [h.projection.ae he.agrees] with p hω
  have hv : G.speed p = F.speed p.1 := by
    funext i
    simp only [Flow.speed,upper,Flow.forward_avg,h.rank,h.space]
  simp only [Function.comp_apply,h.rank,hv] at hω ⊢
  exact hω

variable {K E : Type*} [Field K] [NormedField E] [MeasurableSpace E]
    {Q D : Ω → ℤ → K × K} {g : Ω → Projective.Matrix K} {V : Ω → ℤ → E}

theorem LocalCover.coordinates (h : LocalCover F G μ ν) (hc : LocalCoordinates F μ Q D g) :
    LocalCoordinates G ν (Q ∘ Prod.fst) (D ∘ Prod.fst) (g ∘ Prod.fst) := by
  refine ⟨fun i x => (hc.q_sets i x).preimage measurable_fst,
    fun j x => (hc.d_sets j x).preimage measurable_fst,fun x => (hc.g_sets x).preimage measurable_fst,
    h.projection.ae hc.zero,h.projection.ae hc.free,h.projection.ae hc.nonzero,?_,?_,?_,?_,?_⟩
  · filter_upwards [h.projection.ae hc.reads] with p hp j i l hs
    exact hp j i l ((h.swap _ _ _ _).mp hs)
  · filter_upwards [h.projection.ae hc.fibers] with p hp
    simpa only [Function.comp_apply,h.swap] using hp
  · filter_upwards [h.projection.ae hc.total] with p hp
    simpa only [Function.comp_apply,h.swap] using hp
  · intro k
    filter_upwards [h.projection.ae (hc.spatial k)] with p hp
    simpa only [Function.comp_apply,h.space] using hp
  filter_upwards [h.projection.ae hc.temporal] with p hp
  simpa only [Function.comp_apply,Axis.pos,h.time,h.rank] using hp

theorem LocalCover.horizontal (h : LocalCover F G μ ν) (hv : LocalHorizontal F μ V) :
    LocalHorizontal G ν (V ∘ Prod.fst) := by
  refine ⟨fun i => (hv.measurable i).comp measurable_fst,h.projection.ae hv.injective,?_⟩
  intro t k
  filter_upwards [h.projection.ae (hv.shift t k)] with p hp
  simpa only [Function.comp_apply,h.root,h.relabel] using hp

omit [NormedField E] in
theorem LocalCover.stable (h : LocalCover F G μ ν) (hv : StableHorizontal F μ V) :
    StableHorizontal G ν (V ∘ Prod.fst) := by
  refine ⟨fun i => (hv.measurable i).comp measurable_fst,h.projection.ae hv.injective,?_⟩
  intro t k
  filter_upwards [h.projection.ae (hv.shift t k)] with p hp
  simpa only [Function.comp_apply,h.root,h.relabel] using hp

end Directions.BandGap.Lift
