module

public import Lift30.Ranks.RigiditySpatial
public import Lift30.Ranks.RankCoordinates
public import Lift30.Fields.RealObstruction

/-! # Reading the complete labelled scene of a normalized rank profile -/

@[expose] public section
noncomputable section
open Filter Finset Topology MeasureTheory
open Directions.BandGap.Lift Directions.BandGap.Lift.Rank Directions.BandGap.Lift.Rank.Paths

namespace Lift30.Second

variable {p : Profile}

theorem profile_positions (hn : p.Normal) : Row.Trend p.U 1 := by
  obtain ⟨ht,a,ha⟩ := hn
  rw [Profile.normalized_second ht ha]
  exact Row.Trend.of_cofinite (ha.growth.normalize ha.positive)

theorem profile_times (hn : p.Normal) : Row.Trend p.T 1 := by
  obtain ⟨_,a,ha⟩ := hn
  exact Row.Trend.of_cofinite (ha.rate.normalize ha.clock)

theorem profile_monotone (hn : p.Normal) : Monotone p.T := by
  obtain ⟨ht,a,ha⟩ := hn
  intro i j hij
  exact div_le_div_of_nonneg_right (ht.2.seconds hij) ha.clock.le

theorem profile_ordered (hn : p.Normal) {t i l : ℤ} (h : p.d.rank t i ≤ p.d.rank t l) :
    p.U i-p.T t*p.V i ≤ p.U l-p.T t*p.V l := by
  by_cases he : i = l
  · rw [he]
  have hl := lt_of_le_of_ne h ((p.d.bij _).injective.ne he)
  have hs : p.V i-p.V l = p.σ l-p.σ i := by simp only [Profile.V,neg_sub_neg]
  have hc := hn.crossing i l
  rcases lt_or_gt_of_ne (hn.1.2.distinct.ne he) with hv|hv
  · have ht := profile_monotone hn (hn.1.2.drifts.past hl hv).le
    have hm := mul_le_mul_of_nonneg_left ht ((sub_pos.mpr hv).le.trans_eq hs.symm)
    linarith only [hc,hm]
  · have ht := profile_monotone hn (hn.1.2.drifts.future hl hv)
    have hm := mul_le_mul_of_nonpos_left ht (hs.le.trans (sub_nonpos.mpr hv.le))
    linarith only [hc,hm]

variable {K : Type*} [TopologicalSpace K] {R : Readout K} {w : World K}

/-- A compact state and a profile agree on the rank diagram and velocity marks. -/
structure Encoded (R : Readout K) (w : World K) (p : Profile) : Prop where
  base : Base R w
  ranks : p.d.rank = rank w
  velocities : p.V = R.velocity w
  normal : p.Normal

namespace Encoded

variable (H : Encoded R w p)
include H

theorem swap_iff (t i l : ℤ) :
    swap w t i l ↔ i ≠ l ∧ p.d.hit i l = t := by
  change Flip (rank w t) (rank w (t+1)) i l ↔ _
  rw [← H.ranks]
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := (p.d.order (by omega : t ≤ t+1) h.ne).mp h
    exact ⟨h.ne,by omega⟩
  · rintro ⟨h,ht⟩
    exact (p.d.order (by omega) h).mpr (by omega)

theorem single : (flow K).Single w := by
  intro i l j k hj hk
  exact ((H.swap_iff _ _ _).mp hj).2.symm.trans ((H.swap_iff _ _ _).mp hk).2

def scene : Scene R w p.U p.T (Tail.Active p.grid) where
  tag := Subtype.val
  inj := Subtype.val_injective
  live := by
    intro j
    obtain ⟨i,l,he⟩ := j.property
    exact (H.base.live _).mpr ⟨i,l,(H.swap_iff _ _ _).mpr he⟩
  complete := fun i l h => ⟨Tail.label p.grid h,(H.swap_iff _ _ _).mpr ⟨h,rfl⟩⟩
  secant := by
    intro j i l h
    have ht := ((H.swap_iff _ _ _).mp h).2
    rw [← H.velocities,H.normal.crossing,ht,mul_comm]
  ordered := by
    intro j i l h
    rw [← H.ranks] at h
    rw [← H.velocities]
    exact profile_ordered H.normal h
  trend := profile_positions H.normal

theorem scene_edges : H.scene.edge = Tail.meets p.grid := by
  funext i l j
  exact propext (H.swap_iff j.val i l)

end Encoded

end Lift30.Second

namespace Lift30.Second

variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {R : Readout K} {w : World K} {p : Profile} {ν : ProbabilityMeasure (World K)}

omit [CompactSpace K] [MeasurableSpace K] [BorelSpace K] in
theorem Encoded.scene_conclusions (H : Encoded R w p) (h : Conclusions H.scene) :
    Tail.Supply p.grid p.V p.U p.T ∧
      ClockRigidity p.V (Tail.time p.grid p.T) (Tail.meets p.grid) := by
  have hs := h.supply
  have hr := h.rigidity
  rw [H.scene_edges,← H.velocities] at hs hr
  exact ⟨hs,hr⟩

theorem Encoded.obstruction_data (H : Encoded R w p) (hg : Generous R w)
    {a : ℤ → Row.Speed} (ha : ∀ i, (a i:ℝ) = R.velocity w i)
    {ξ : ProbabilityMeasure Row.Speed} (hd : NullSingletonClass (ξ:Measure Row.Speed))
    (hl : Row.RowLaw a (ξ:Measure Row.Speed)) (hS : SquareInput R w ν) :
    Tail.Supply p.grid p.V p.U p.T ∧
      ClockRigidity p.V (Tail.time p.grid p.T) (Tail.meets p.grid) :=
  H.scene_conclusions <| Scene.conclusions_of_laws H.base (profile_times H.normal)
    H.single hg ha hd hl hS

end Lift30.Second
