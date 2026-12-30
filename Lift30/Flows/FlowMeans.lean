/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.FlowConditional

/-!
# The two conditional averages of a bounded exchange observable
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average
variable {Ω : Type*}

namespace Flow

variable (P : Flow Ω)

variable {P} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {G : Ω → ℝ} {A : Set Ω} {C : ℝ}


omit [MeasurableSpace Ω] in
theorem joint_space (P : Flow Ω) (hb : ∀ ω, |G ω| ≤ C) (ω : Ω) :
    upper P.time.pos (upper P.space.pos G) (P.space.pos ω) =
      upper P.time.pos (upper P.space.pos G) ω := by
  rw [upper_comp (P.comm 1 1)]
  have he : (upper P.space.pos G) ∘ P.space.pos = upper P.space.pos G :=
    funext (upper_invariant hb _)
  rw [he]

theorem Stationary.means (h : P.Stationary μ) (hm : Measurable G)
    (hb : ∀ ω, |G ω| ≤ C) :
    upper P.space.pos (upper P.follow.pos G) =ᵐ[μ]
      upper P.time.pos (upper P.space.pos G) := by
  have hs : MeasurePreserving P.space.pos μ μ := h.space 1
  have ht : MeasurePreserving P.time.pos μ μ := h.time 1
  have hf : MeasurePreserving P.follow.pos μ μ := h.follow 1
  have hU := measurable_upper hf.measurable hm
  have hV := measurable_upper hs.measurable hm
  have h₁ := abs_upper_le hb P.follow.pos
  have h₂ := abs_upper_le hb P.space.pos
  refine ae_eq_of_fixed_integrals (measurable_upper hs.measurable hU)
    (measurable_upper ht.measurable hV)
    (integrable_upper hs hU h₁) (integrable_upper ht hV h₂)
    (upper_invariant h₁ _) (P.joint_space hb) ?_
  intro A ha ha'
  rw [integral_upper_eq (restrict_invariant hs ha ha') hU h₁]
  have h₃ := upper_on hf hm hb A
  have h₄ := upper_on ht hV h₂ A
  refine tendsto_nhds_unique (h₃.congr' ?_) h₄
  filter_upwards with n
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simpa only [P.follow.nat_move,P.time.nat_move] using h.conditional hm hb ha ha' j

end Flow

end Directions.BandGap.Lift.Rank
