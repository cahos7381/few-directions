module

public import Directions.Rotation.Volterra27Saving

/-!
# Normalized quantiles, their tails and the middle measure
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

/-- Normalize the endpoint bound to one. After centering at the mean,
the signed first moments of the two half-laws are opposite. -/
structure Shape (f g : ℝ → ℝ) : Prop where
  mono : Monotone f
  mono' : Monotone g
  order : 0 ≤ f 0 + g 0
  cap : f 1 ≤ 1
  cap' : g 1 ≤ 1
  equal : (∫ u in (0:ℝ)..1, f u) = ∫ u in (0:ℝ)..1, g u

abbrev posTail (f : ℝ → ℝ) (x : ℝ) := upper f (1-x)
abbrev negTail (g : ℝ → ℝ) (x : ℝ) := lower g (1-x)
abbrev middle (f g : ℝ → ℝ) (m : ℝ) := center f g (1-m)

variable {f g : ℝ → ℝ} {m x y : ℝ}

theorem Shape.bound (h : Shape f g) : f 1 ≤ 3/2 := h.cap.trans (by norm_num)
theorem Shape.bound' (h : Shape f g) : g 1 ≤ 3/2 := h.cap'.trans (by norm_num)

theorem Shape.order_at (h : Shape f g) (hm : m ≤ 1) : -g (1-m) ≤ f (1-m) := by
  linarith only [h.order,h.mono (sub_nonneg.mpr hm),h.mono' (sub_nonneg.mpr hm)]

theorem Shape.positive_side (h : Shape f g) (hx : x ≤ m) :
    Within (posTail f x) (f (1-m)) (3/2) :=
  within_mono (portion_upper h.mono h.bound _) (h.mono (sub_le_sub_left hx _)) le_rfl

theorem Shape.negative_side (h : Shape f g) (hy : y ≤ m) :
    Within (negTail g y) (-3/2) (-g (1-m)) :=
  within_mono (portion_lower h.mono' h.bound' _) le_rfl
    (neg_le_neg (h.mono' (sub_le_sub_left hy _)))

theorem Shape.mid (h : Shape f g) (hm : m ≤ 1) :
    Within (middle f g m) (-g (1-m)) (f (1-m)) :=
  portion_center h.mono h.mono' h.order (sub_nonneg.mpr hm)

theorem Shape.pos_box (h : Shape f g) (hx : x ∈ Icc (0:ℝ) 1) : Bounded (posTail f x) := by
  refine within_mono (h.positive_side (le_refl x)) ?_ le_rfl
  linarith only [h.order_at hx.2,h.mono' (sub_le_self (1:ℝ) hx.1),h.bound']

theorem Shape.neg_box (h : Shape f g) (hy : y ∈ Icc (0:ℝ) 1) : Bounded (negTail g y) := by
  refine within_mono (h.negative_side (le_refl y)) le_rfl ?_
  linarith only [h.order_at hy.2,h.mono (sub_le_self (1:ℝ) hy.1),h.bound]

theorem Shape.middle_box (h : Shape f g) (hm : m ∈ Icc (0:ℝ) 1) : Bounded (middle f g m) := by
  refine within_mono (h.mid hm.2) ?_ ?_
  · linarith only [h.mono' (sub_le_self (1:ℝ) hm.1),h.bound']
  exact (h.mono (sub_le_self (1:ℝ) hm.1)).trans h.bound

theorem Shape.decompose (h : Shape f g) (hm : m ∈ Icc (0:ℝ) 1) :
    slice f g = posTail f m + negTail g m + middle f g m := by
  rw [slice_add h.mono h.mono' (sub_nonneg.mpr hm.2) (sub_le_self _ hm.1),add_comm (lower _ _)]

theorem pos_mass (hf : Monotone f) (hx : 0 ≤ x) : mass (posTail f x) = x/2 := by
  rw [law_mass (portion_law hf.measurable (1-x)) (sub_le_self _ hx)]
  ring

theorem neg_mass (hg : Monotone g) (hy : 0 ≤ y) : mass (negTail g y) = y/2 := by
  rw [law_mass (portion_law (f := fun u => -g u) hg.measurable.neg (1-y)) (sub_le_self _ hy)]
  ring

theorem Shape.slice_mass (h : Shape f g) : mass (slice f g) = 1 := by
  unfold slice
  rw [mass_add,law_mass (portion_law (f := fun u => -g u) h.mono'.measurable.neg _) zero_le_one,
    law_mass (portion_law h.mono.measurable _) zero_le_one]
  norm_num

theorem Shape.middle_mass (h : Shape f g) (hm : m ∈ Icc (0:ℝ) 1) :
    mass (middle f g m) = 1-m := by
  have hs := h.slice_mass
  rw [h.decompose hm,mass_add,mass_add,pos_mass h.mono hm.1,neg_mass h.mono' hm.1] at hs
  linarith only [hs]

theorem Shape.slice_box (h : Shape f g) : Bounded (slice f g) := by
  have hm : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  rw [h.decompose hm]
  exact bounded_sum (bounded_sum (h.pos_box hm) (h.neg_box hm)) (h.middle_box hm)

end Directions.Volterra
