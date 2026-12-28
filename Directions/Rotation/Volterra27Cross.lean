module

public import Directions.Rotation.Volterra27First

/-!
# Exact cross terms for unequal upper and lower tails
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

variable {f g : ℝ → ℝ} {m x y : ℝ}

theorem Shape.pos_middle (h : Shape f g) (hm : m ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) m) :
    energy (posTail f x) (middle f g m) =
      total f x / 2 * (1-m) - x/2 * ((total g m - total f m)/2) := by
  have h₁ : Within (middle f g m) (-3/2) (f (1-m)) := by
    refine within_mono (h.mid hm.2) ?_ le_rfl
    linarith only [h.mono' (sub_le_self (1:ℝ) hm.1),h.bound']
  rw [forward (h.positive_side hx.2) h₁ le_rfl (h.pos_box ⟨hx.1,hx.2.trans hm.2⟩)
    (h.middle_box hm), pos_first h.mono hx.1,pos_mass h.mono hx.1,
    h.middle_mass hm,h.middle_first hm]

theorem Shape.neg_middle (h : Shape f g) (hm : m ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) m) :
    energy (negTail g y) (middle f g m) =
      (total g m - total f m)/2 * (y/2) - (1-m) * (-total g y / 2) := by
  have h₁ : Within (middle f g m) (-g (1-m)) (3/2) :=
    within_mono (h.mid hm.2) le_rfl ((h.mono (sub_le_self (1:ℝ) hm.1)).trans h.bound)
  rw [backward h₁ (h.negative_side hy.2) le_rfl (h.middle_box hm)
    (h.neg_box ⟨hy.1,hy.2.trans hm.2⟩),neg_first h.mono' hy.1,neg_mass h.mono' hy.1,
    h.middle_mass hm,h.middle_first hm]

theorem Shape.opposite (h : Shape f g) (hm : m ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) m) (hy : y ∈ Icc (0:ℝ) m) :
    energy (posTail f x) (negTail g y) = total f x/2*(y/2) - x/2*(-total g y/2) := by
  rw [forward (h.positive_side hx.2) (h.negative_side hy.2) (h.order_at hm.2)
    (h.pos_box ⟨hx.1,hx.2.trans hm.2⟩) (h.neg_box ⟨hy.1,hy.2.trans hm.2⟩),
    pos_first h.mono hx.1,pos_mass h.mono hx.1,neg_first h.mono' hy.1,neg_mass h.mono' hy.1]

theorem Shape.saving_eq (h : Shape f g) (hm : m ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) m) (hy : y ∈ Icc (0:ℝ) m) :
    saving (posTail f x + negTail g y) (middle f g m) = benefit f g m x y := by
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans hm.2⟩
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨hy.1,hy.2.trans hm.2⟩
  have hp := h.pos_box hx'
  have hn := h.neg_box hy'
  rw [saving,energy_add_first hp hn (bounded_sum hp hn),
    energy_add_second hp hp hn,energy_add_second hn hp hn,energy_comm hn hp,
    energy_add_first hp hn (h.middle_box hm),h.pos_middle hm hx,h.neg_middle hm hy,
    h.opposite hm hx hy,h.pos_energy hx',h.neg_energy hy',benefit]
  ring

end Directions.Volterra
