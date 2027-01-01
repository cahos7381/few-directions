/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.WildGrowth

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}

open Directions.LatticeGap

theorem Intact.peak (h : Intact x) : Peak (clockData x) (hand x) := by
  obtain ⟨_,_,hr⟩ := h.reads
  obtain ⟨_,_,hg⟩ := h.exists_rec
  exact hr.principal h.travels hg.regular.typical.speeds hg.many

theorem Intact.injective (h : Intact x) : Injective (velocity x) :=
  fun _ _ he => h.inj (neg_injective he)

theorem position_zero (x : State B) : position x 0 = 0 := by
  simp [position]

theorem velocity_root (x : State B) (t k i : ℤ) :
    velocity ((system B).root x t k) ((system B).rank x t i-k) = velocity x i :=
  congrArg Neg.neg ((system B).speed_root x t k i)

theorem velocity_space (x : State B) (k i : ℤ) :
    velocity ((system B).space.move k x) i = velocity x (i+k) :=
  congrArg Neg.neg ((system B).speed_spatial x k i)

def current (x : State B) (j i : ℤ) := position x i-time x j*velocity x i

namespace Normal

theorem normalized (h : Normal x) {a : ℝ}
    (hc : Calibrated (X x) (Y x) (watch x) ((system B).speed x) a
      (clockSpeed (clockData x))) :
    position x = (fun i => Y x i/a) := by
  funext i
  have he := hc.crossing h.physical.crossing i 0
  have hz : Y x 0 = 0 := by simp [Y]
  simp only [hz,zero_div,sub_zero] at he
  exact he.symm

theorem position_growth (h : Normal x) : UnitGrowth (position x) := by
  obtain ⟨_,hc⟩ := h.growth
  rw [h.normalized hc]
  exact hc.growth.normalize hc.positive

theorem time_growth (h : Normal x) : UnitGrowth (time x) := by
  obtain ⟨_,hc⟩ := h.growth
  exact hc.rate.normalize hc.clock

theorem time_zero (h : Normal x) : time x 0 = 0 := by
  change watch x 0 / _ = 0
  rw [h.physical.origin,zero_div]

theorem time_mono (h : Normal x) : Monotone (time x) := by
  obtain ⟨_,hc⟩ := h.growth
  exact fun _ _ hj => div_le_div_of_nonneg_right (h.physical.seconds hj) hc.clock.le

theorem position_mono (h : Normal x) : Monotone (position x) := by
  obtain ⟨_,hc⟩ := h.growth
  rw [h.normalized hc]
  exact fun _ _ hj => div_le_div_of_nonneg_right (h.physical.position hj) hc.positive.le

theorem meet (h : Normal x) (i k : ℤ) :
    position x i-position x k =
      time x ((system B).timeOf x i k)*(velocity x i-velocity x k) := by
  obtain ⟨_,hc⟩ := h.growth
  rw [h.normalized hc,mul_comm]
  exact hc.crossing h.physical.crossing i k

theorem swap (h : Normal x) (hs : (system B).Swap x j i k) :
    position x i-position x k = time x j*(velocity x i-velocity x k) := by
  rw [h.meet,h.single.timeOf_eq hs]

theorem ordered (h : Normal x) (hr : (system B).rank x j i < (system B).rank x j k) :
    current x j i ≤ current x j k := by
  obtain ⟨a,hc⟩ := h.growth
  have hm := h.physical.comparison hr
  have ha := hc.positive
  have hb := hc.clock
  rw [current,current,h.normalized hc]
  change Y x i / a - watch x j / clockSpeed (clockData x) * (-(system B).speed x i) ≤
    Y x k / a - watch x j / clockSpeed (clockData x) * (-(system B).speed x k)
  field_simp
  linear_combination clockSpeed (clockData x) * hm + watch x j * hc.horizontal k i

theorem time_root (h : Normal x) {t a : ℤ} (h' : Normal ((system B).root x t a)) (i : ℤ) :
    time ((system B).root x t a) i = time x (t+i)-time x t := by
  obtain ⟨_,_,hr⟩ := h.reads
  obtain ⟨_,hc⟩ := h.growth
  obtain ⟨_,hc'⟩ := h'.growth
  exact (h.rotated t a).clock hr.observes ⟨_,h.peak⟩ ⟨_,h'.peak⟩ hc.clock hc.rate hc'.rate i

theorem position_root (h : Normal x) {t a : ℤ} (h' : Normal ((system B).root x t a))
    (i k : ℤ) :
    position ((system B).root x t a) ((system B).rank x t i-a) -
      position ((system B).root x t a) ((system B).rank x t k-a) =
      current x t i-current x t k := by
  by_cases he : i=k
  · simp [he]
  have hs := ((system B).swap_root x t a ((system B).timeOf x i k-t) i k).mpr
    (by rw [add_sub_cancel]; exact h.timeOf he)
  rw [h'.swap hs,h.time_root h',add_sub_cancel,velocity_root,velocity_root,current,current]
  linear_combination -h.meet i k

theorem position_space (h : Normal x) {k : ℤ} (h' : Normal ((system B).space.move k x))
    (i : ℤ) :
    position ((system B).space.move k x) i = position x (i+k)-position x k := by
  have hx : Normal ((system B).root x 0 k) := by rwa [Flow.root,(system B).time.zero]
  have he := h.position_root hx (i+k) k
  simpa only [Flow.root,(system B).time.zero,(system B).initial,add_sub_cancel_right,sub_self,
    position_zero,sub_zero,current,h.time_zero,zero_mul] using he

end Normal
end Drawing
end Directions.BandGap.Lift.Rank.Wild
