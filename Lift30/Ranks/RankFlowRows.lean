/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Ranks.RankFlowModel

/-!
# Normalized rows along the original flow axes
-/

@[expose] public section
noncomputable section
open Filter Function MeasureTheory
open scoped Classical Topology

namespace Directions.BandGap.Lift.Rank.Flow

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {F : Flow Ω}
    {X : Ω → ℤ → ℝ} {R : Ω → Ratios} {P : Ω → Profile}

namespace Represents

theorem speed_injective (h : F.Represents μ X R P) :
    ∀ᵐ ω ∂μ, Injective (F.speed ω) := by
  filter_upwards [h.agrees] with ω hw
  rw [← hw.2.2.2]
  exact (h.ready ω).injective

theorem contact (h : F.Represents μ X R P) :
    ∀ᵐ ω ∂μ, ∀ t i k, F.Swap ω t i k ↔ i ≠ k ∧ (P ω).grid.hit i k = t := by
  filter_upwards [h.agrees] with ω hw t i k
  unfold Swap
  rw [← hw.1]
  by_cases hi : i = k
  · subst k
    simp [Flip]
  change _ ↔ _ ∧ (P ω).d.hit i k = t
  rw [(P ω).d.order (by omega) hi]
  omega

theorem ready_ae (h : F.Represents μ X R P) : ∀ᵐ ω ∂μ, (P ω).Ready :=
  Eventually.of_forall h.ready

variable [IsFiniteMeasure μ]

theorem process (h : F.Represents μ X R P) :
    Tail.Process μ (fun ω => (P ω).grid) (fun ω => (P ω).V) (fun ω => (P ω).U) :=
  h.source.process h.ready_ae

theorem rows (h : F.Represents μ X R P) (hs : F.Stationary μ) :
    ∀ᵐ ω ∂μ, Tail.Preliminary (P ω).grid (P ω).V (P ω).U (P ω).T ∧
      Tail.Readback (P ω).grid (P ω).V (P ω).U (P ω).T := by
  filter_upwards [h.source.rows h.ready_ae,h.agrees,hs.speed_law h.speed_injective]
    with ω he hw hl
  apply he
  unfold Profile.V
  rw [hw.2.2.2]
  exact hl

theorem normal (h : F.Represents μ X R P) : ∀ᵐ ω ∂μ, (P ω).Normal :=
  h.source.normal h.ready_ae

theorem motion (h : F.Represents μ X R P) (hs : F.Stationary μ) (t k : ℤ) :
    ∀ᵐ ω ∂μ, (∀ j, (P (F.root ω t k)).T j = (P ω).T (t+j)-(P ω).T t) ∧
      ∃ b, Tail.Motion (P ω).grid (P (F.root ω t k)).grid
        (P ω).V (P ω).U (P (F.root ω t k)).V (P (F.root ω t k)).U
        (t,k) (F.relabel ω t k) ((P ω).T t) b := by
  filter_upwards [h.normal,(hs.root t k).quasiMeasurePreserving.ae h.normal,h.shifts t k]
    with ω hp hq he
  exact ⟨he.tick hp hq,_,he.motion hp hq (h.ready ω)⟩

end Represents

theorem Marked.rows [IsFiniteMeasure μ] [NeZero μ] (h : F.Marked μ X R)
    (hs : F.Stationary μ) (ht : ∀ᵐ ω ∂μ, F.Single ω)
    (hi : ∀ᵐ ω ∂μ, Injective (F.speed ω)) (hx : ∀ᵐ ω ∂μ, Injective (X ω)) :
    ∃ P, F.Represents μ X R P ∧
      Tail.Process μ (fun ω => (P ω).grid) (fun ω => (P ω).V) (fun ω => (P ω).U) ∧
      ∀ᵐ ω ∂μ, Tail.Preliminary (P ω).grid (P ω).V (P ω).U (P ω).T ∧
        Tail.Readback (P ω).grid (P ω).V (P ω).U (P ω).T := by
  obtain ⟨P,hP⟩ := h.represents hs ht hi hx
  exact ⟨P,hP,hP.process,hP.rows hs⟩

end Directions.BandGap.Lift.Rank.Flow

