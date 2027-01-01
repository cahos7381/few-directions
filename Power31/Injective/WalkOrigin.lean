/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WalkTotal

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

open _root_.Lift30
namespace Walking

variable {L M : ℝ}

variable {y : Scene B} {π : ProbabilityMeasure (Scene B)} {ν : Measure (Scene B)}
  {N : ℕ → ℕ} {d : ℕ → Tail.Window → Paint}

def source (x : State B) (t i : ℤ) := invFun ((system B).rank x t) i

theorem source_rank (x : State B) (t i : ℤ) :
    source x t ((system B).rank x t i) = i :=
  leftInverse_invFun ((system B).bij x t).1 i

theorem rank_source (x : State B) (t i : ℤ) :
    (system B).rank x t (source x t i) = i :=
  rightInverse_invFun ((system B).bij x t).2 i

theorem cross_source (x : State B) (t a i : ℤ) :
    (system B).rank x t (source x t (a+i))-a = i := by
  rw [rank_source,add_sub_cancel_left]

theorem swap_source (x : State B) (t a j i k : ℤ) :
    (system B).Swap ((system B).root x t a) j i k ↔
      (system B).Swap x (t+j) (source x t (a+i)) (source x t (a+k)) := by
  simpa only [cross_source] using
    (system B).swap_root x t a j (source x t (a+i)) (source x t (a+k))

theorem source_in (x : State B) (L : ℝ) (t a : ℤ) :
    (0:ℤ) ∈ people ((system B).root x t a) L ↔ source x t a ∈ people x L := by
  simpa only [rank_source] using sees x L t (source x t a)

theorem source_signal (h : Nice L x) (t a : ℤ)
    (p : people x L) (hp : source x t a = p) :
    signal L ((system B).root x t a) = along x L p-center L x := by
  have he : (system B).rank x t p = a := by rw [←hp,rank_source]
  exact he ▸ signal_at h.centered t p

theorem source_off (x : State B) (t a : ℤ) (hp : source x t a ∉ people x L) :
    signal L ((system B).root x t a) = 0 := by
  have he : ¬ |velocity ((system B).root x t a) 0| < L :=
    mt (source_in x L t a).mp hp
  rw [signal,wave,mass,ite_eq_right he,ite_eq_right he,mul_zero,sub_zero]

theorem dec_hue (x : State B) (L : ℝ) (d : Tail.Window → Paint) (t a : ℤ)
    (w : Tail.Window) (k : Fin 7) :
    hue ((move B).root (decorate L x d) t a) w k = (d ((t,a)+w) k:ℝ) := by
  rw [Paths.root_eq,hue_shift]
  rfl

theorem dec_badge (x : State B) (L : ℝ) (d : Tail.Window → Paint) (t a : ℤ)
    (j i : ℤ) :
    badge ((move B).root (decorate L x d) t a) (j,i) =
      notice L ((system B).root x (t+j) (a+i)) := by
  rw [Paths.root_eq,badge_shift]
  rfl

end Walking
end Drawing
end Directions.BandGap.Lift.Rank.Wild
