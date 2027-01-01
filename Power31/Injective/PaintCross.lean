/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.PaintReport

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

open _root_.Lift30
namespace Bands
namespace Kit
variable {L : ℝ} {D : Kit x L}
attribute [local irreducible] velocity
namespace Packet
variable {F : Packet D} {π : ProbabilityMeasure MacroPoint}

open Walking
variable {j k i t a₀ : ℤ} {y : Scene B} {ν : ProbabilityMeasure (Scene B)}

namespace Run
variable (R : Run F y)

abbrev shifted (m : ℕ) (j i : ℤ) :=
  F.levelAt (R.s m) (R.t m+j) (R.index m i)

theorem local_sec (m : ℕ) (hi : R.index m i ∈ people x L)
    (hk : R.index m k ∈ people x L)
    (he : (system B).Swap x (R.t m+j) (R.index m i) (R.index m k)) :
    R.t m+j ∈ labels x L ∧
    (R.shifted m j k-R.shifted m j i)/(R.countAt m k-R.countAt m i) = R.rowC m j := by
  let p : people x L := ⟨R.index m i,hi⟩
  let q : people x L := ⟨R.index m k,hk⟩
  let a : labels x L := ⟨R.t m+j,p,q,he⟩
  refine ⟨a.property,?_⟩
  change (F.levelAt (R.s m) a q - F.levelAt (R.s m) a p) /
    (R.countAt m k-R.countAt m i) = F.speedMark (R.s m) a
  rw [level_in,level_in,countAt,countAt,source_signal R.X.toNice _ _ q rfl,
    source_signal R.X.toNice _ _ p rfl,sub_sub_sub_cancel_right,speed_in]
  have ha : joins x L p q a := he
  have hn := (D.drawn.along_injective L).ne (edge_ne ha).symm
  apply (div_eq_iff (sub_ne_zero.mpr hn)).mpr
  change F.U (R.s m) q - whenAt x L a/F.size (R.s m)*F.A (R.s m) q -
    (F.U (R.s m) p - whenAt x L a/F.size (R.s m)*F.A (R.s m) p) = _
  unfold size
  linarith only [F.eq (R.s m) q p a (Drawing.reverse ha)]

theorem velocity_eq (hi : i ∈ people (ground y) L) (hk : k ∈ people (ground y) L)
    (hne : i ≠ k) (he : (system B).Swap (ground y) j i k) (R : Run F y) :
    rate y j = (Walking.height y k-Walking.height y i) /
      (dev (ground y) L k-dev (ground y) L i) := by
  have ht := ((R.carried j k).sub (R.carried j i)).div
    ((R.d_limit k).sub (R.d_limit i)) (R.d_ne hi hk hne)
  have hh : ∀ᶠ m in atTop, R.t m+j ∈ labels x L ∧
      (R.shifted m j k-R.shifted m j i)/(R.countAt m k-R.countAt m i) = R.rowC m j := by
    filter_upwards [R.exchange he,R.inside hi,R.inside hk] with m hm h₁ h₂
    exact R.local_sec m h₁ h₂ hm
  exact R.rate_eq (ht.congr' (hh.mono fun _ h => h.2)) (hh.mono fun _ h => h.1)

include R in
theorem crossing (i k : ℤ) (hi : i ∈ people (ground y) L) (hk : k ∈ people (ground y) L)
    (hne : i ≠ k) :
    Walking.height y k-Walking.height y i =
      Walking.slope L y ((system B).timeOf (ground y) i k) *
        (velocity (ground y) k-velocity (ground y) i) := by
  have he := (div_eq_iff (R.d_ne hi hk hne)).mp
    (R.velocity_eq hi hk hne (R.Y.known.timeOf hne)).symm
  rw [he,R.d_eq hi,R.d_eq hk,sub_sub_sub_cancel_right,Walking.slope]
  ring

theorem ready (R : Run F y) : Ready L y :=
  ⟨R.Y,R.crossing,fun i => ⟨R.fixed_mask i,R.fixed_dir i⟩,R.active,R.report_eq⟩

end Run

end Packet

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
