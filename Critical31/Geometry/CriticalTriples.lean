/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Geometry.CriticalFull

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Heights and order constraints along consecutive singleton rays. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

namespace Front

theorem mix_left_strict (hl : x < y) (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    mix x a z b < mix y a z b := by
  rw [mix,mix,div_lt_div_iff_of_pos_right (add_pos ha hb),add_lt_add_iff_right]
  exact mul_lt_mul_of_pos_right hl ha

theorem mix_right_strict (hl : x < y) (ha : 0 < a) (hb : 0 < b) (z : ℝ) :
    mix z a x b < mix z a y b := by
  rw [mix_swap,mix_swap z a y]
  exact mix_left_strict hl hb ha z

variable (h : Front P)
include h

theorem singleton_product (e : Adjacent P x y) (hx : SingleRay P x) (hy : SingleRay P y)
    (ha : a ∈ lower P x) (hb : b ∈ lower P y) : a*b = 1 := by
  have hp := lower_pos ha
  have hq := lower_pos hb
  have h₁ := mix_lt e.lt zero_lt_one hq
  have h₂ := mix_lt e.lt hp zero_lt_one
  have he := h.only e hx hy (mix_chord hx.one hb) (mix_chord' ha hy.one)
    h₁.1 h₁.2 h₂.1 h₂.2
  rw [mix,mix,div_eq_div_iff (add_pos zero_lt_one hq).ne' (add_pos hp zero_lt_one).ne'] at he
  apply mul_left_cancel₀ (sub_pos.mpr e.lt).ne'
  linarith

theorem triple_between (e : Adjacent P x y) (f : Adjacent P y t)
    (hx : SingleRay P x) (hy : SingleRay P y) (ht : SingleRay P t)
    (ha : a ∈ lower P x) (hc : c ∈ lower P t) :
    mix x 1 t c ≤ y ∧ y ≤ mix x a t 1 := by
  have hp := lower_pos ha
  have hq := lower_pos hc
  have h₁ := mix_lt (e.lt.trans f.lt) zero_lt_one hq
  have h₂ := mix_lt (e.lt.trans f.lt) hp zero_lt_one
  have h₃ := mix_lt f.lt zero_lt_one hq
  have h₄ := mix_lt e.lt hp zero_lt_one
  constructor
  · by_contra! hh
    exact (mix_left_strict e.lt zero_lt_one hq t).ne
      (h.only f hy ht (mix_chord hx.one hc) (mix_chord hy.one hc) hh h₁.2 h₃.1 h₃.2)
  by_contra! hh
  exact (mix_right_strict f.lt hp zero_lt_one x).ne
    (h.only e hx hy (mix_chord' ha hy.one) (mix_chord' ha ht.one) h₄.1 h₄.2 h₂.1 hh)

theorem triple_low (e : Adjacent P x y) (f : Adjacent P y t)
    (hx : SingleRay P x) (hy : SingleRay P y) (ht : SingleRay P t)
    (ha : a ∈ lower P x) (hb : b ∈ lower P y) (hc : c ∈ lower P t) : a ≤ 1 := by
  have h₁ := h.singleton_product e hx hy ha hb
  have h₂ := h.singleton_product f hy ht hb hc
  have he : c = a := by
    apply mul_left_cancel₀ (lower_pos hb).ne'
    rw [h₂,mul_comm,h₁]
  obtain ⟨hl,hu⟩ := h.triple_between e f hx hy ht ha hc
  have hh := hl.trans hu
  rw [he,mix,mix,add_comm a 1,div_le_div_iff_of_pos_right (add_pos zero_lt_one (lower_pos ha))] at hh
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (e.lt.trans f.lt))
  linarith

theorem opposite_one (hx : SingleRay P x) (ha : a ∈ lower P x) (he : a = 1) :
    UnitPair P x := by
  refine ⟨hx,?_⟩
  apply Eq.symm
  apply eq_of_subset_of_card_le
  · exact singleton_subset_iff.mpr (he ▸ ha)
  rw [h.balance,hx.card,card_singleton]

theorem unit_mid (e : Adjacent P x y) (f : Adjacent P y t)
    (hx : UnitPair P x) (hy : SingleRay P y) (ht : UnitPair P t) :
    t = 2*y-x := by
  obtain ⟨hl,hu⟩ := h.triple_between e f hx.1 hy ht.1 hx.minus ht.minus
  unfold mix at hl hu
  linarith

theorem complete_unit (e : Adjacent P x y) (hx : UnitPair P x) (hy : SingleRay P y) :
    UnitPair P y := by
  obtain ⟨b,hb⟩ := h.down e.right
  exact h.opposite_one hy hb (by simpa using h.singleton_product e hx.1 hy hx.minus hb)

end Front

end Directions.Critical
