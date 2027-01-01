/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Limit.StepLaw
public import Lift30.Flows.DrawingRows

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {S : ℕ → Sheet B} {w : ℕ → Tail.Window}

theorem encode_horiz (x : State B) : Rank.Drawing.horiz (encode x) = horiz x := by
  funext i
  rw [Rank.Drawing.horiz,encode_marks]
  rfl

theorem encode_clock (x : State B) : Rank.Drawing.clockData (encode x) = clockData x := by
  funext i j
  rw [Rank.Drawing.clockData,encode_marks]
  rfl

theorem encode_swap (h : (system B).UnitSteps x) (t i k : ℤ) :
    (Rank.Drawing.system B).Swap (encode x) t i k ↔ (system B).Swap x t i k := by
  rw [Rank.Flow.Swap,encode_rank h]
  rfl

theorem encode_single (h : (system B).UnitSteps x) (hs : (system B).Single x) :
    (Rank.Drawing.system B).Single (encode x) := by
  intro i k j l h₁ h₂
  exact hs ((encode_swap h _ _ _).mp h₁) ((encode_swap h _ _ _).mp h₂)

theorem encode_paired (h : (system B).UnitSteps x) (hp : (system B).Paired x) :
    Rank.Drawing.Paired (encode x) := by
  rw [Rank.Drawing.Paired,encode_rank h,encode_swap h,encode_swap h]
  exact hp

theorem Reads.layered (h : Reads x S w) : Layered (clockData x) (Slope S w) := by
  refine ⟨?_,⟨1,?_⟩,_,fun _ => 0,h.observes,Eventually.of_forall (fun _ => le_rfl),
    ?_,0,1,h.strict (by decide),?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with he|he
    · subst j
      exact Eventually.of_forall fun _ => le_rfl
    exact (h.strict he).mono fun _ hh => hh.le
  · intro i j hij
    have hn : i ≠ j := by intro he; subst j; simp at hij
    rcases lt_or_gt_of_ne hn with he|he
    · exact (h.strict he).mono fun _ hh => hh.ne
    exact (h.strict he).mono fun _ hh => hh.ne'
  · intro i j
    exact Eventually.of_forall fun _ => by simp [Slope]
  simpa only [zero_div] using
    (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))

theorem Reads.encode_drawn (h : Reads x S w) (hu : (system B).UnitSteps x) :
    (Rank.Drawing.system B).Drawing (encode x)
      (Rank.Drawing.horiz (encode x)) (Rank.Drawing.clockData (encode x)) := by
  rw [encode_horiz,encode_clock]
  refine ⟨Slope S w,Xcoord S w,Ycoord S w,h.layered,?_,?_,h.horizontal⟩
  · intro t i k hs hl
    rw [encode_rank hu] at hl
    filter_upwards [h.swap ((encode_swap hu _ _ _).mp hs),h.ranks t i,h.ranks t k] with n hn hi hk
    exact (S n).order_at (w n) hn (by rwa [hi,hk])
  intro t i k hs
  exact (h.swap ((encode_swap hu _ _ _).mp hs)).mono fun n hn => (S n).meet_at (w n) hn

def Readable (x : State B) := ∃ S w, Reads x S w

theorem encode_marked (h : (system B).Stationary μ)
    (hr : ∀ᵐ x ∂μ, Readable x) (hu : ∀ᵐ x ∂μ, (system B).UnitSteps x) :
    (Rank.Drawing.system B).Marked (μ.map encode) Rank.Drawing.horiz Rank.Drawing.clockData := by
  have hv : ∀ᵐ x ∂μ, Paths.Valid x.1 := hr.mono fun _ ⟨_,_,hh⟩ => hh.validGraph
  refine ⟨fun i => (Rank.Drawing.continuous_horiz i).measurable,
    fun i j => (Rank.Drawing.continuous_clock i j).measurable,?_,?_⟩
  · intro t k
    apply encode_ae h hv hu
    filter_upwards [hu,hr] with x hx hh
    obtain ⟨_,_,he⟩ := hh
    rw [←encode_root,encode_horiz,encode_clock,encode_horiz,encode_clock,encode_rank hx]
    exact ⟨he.transport t k,he.rotated t k⟩
  apply encode_ae h hv hu
  filter_upwards [hu,hr] with x hx hh
  obtain ⟨_,_,he⟩ := hh
  exact he.encode_drawn hx

end Drawing
end Directions.BandGap.Lift.Rank.Wild
