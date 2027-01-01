/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Segments.SystemTripodTable

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Constancy of the signed areas throughout an interval of tripod parameters. -/

namespace System

namespace TripodOrder

open Cert Atlas OrderTypes

def safe (p : Poly) : Bool := p.vanishes || p.positive || (-p).positive

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem signed :
    (marks.all fun x => marks.all fun y => marks.all fun z => safe (area x y z)) = true :=
  by decide +kernel

theorem agree {p : Poly} (h : safe p = true) {x y u v a b : ℝ}
    (hu : 0 < u) (hv : 0 < v) (ha : 0 < a) (hb : 0 < b)
    (hx : p.At u (a*x)) (hy : p.At v (b*y)) : signReal x = signReal y := by
  simp only [safe,Bool.or_eq_true] at h
  rcases h with (h|h)|h
  · have he := (mul_eq_zero.mp (hx.vanish h)).resolve_left ha.ne'
    have hf := (mul_eq_zero.mp (hy.vanish h)).resolve_left hb.ne'
    rw [he,hf]
  · have he := (mul_pos_iff_of_pos_left ha).mp (hx.positive hu h)
    have hf := (mul_pos_iff_of_pos_left hb).mp (hy.positive hv h)
    rw [signReal_pos.mpr he,signReal_pos.mpr hf]
  have he := neg_of_mul_neg_right (neg_pos.mp (hx.neg.positive hu h)) ha.le
  have hf := neg_of_mul_neg_right (neg_pos.mp (hy.neg.positive hv h)) hb.le
  rw [signReal_neg.mpr he,signReal_neg.mpr hf]

theorem chart {t : ℝ} (ht : 7/5 < t) (hs : t < 2) :
    ∃ u : ℝ, 0 < u ∧ (2-t)*u = 5*t-7 ∧ 0 < D u ^ 2 := by
  have hx := sub_pos.mpr hs
  have hy : 0 < 5*t-7 := by linarith
  have hz := div_pos hy hx
  refine ⟨_,hz,mul_div_cancel₀ _ hx.ne',?_⟩
  unfold D
  positivity

theorem same {q t r s : ℝ} (h₁ : Tripod.Valid q t) (h₂ : Tripod.Valid r s)
    (ht : 7/5<t) (ht' : t<2) (hs : 7/5<s) (hs' : s<2) :
    SameOrder (Tripod.shape q t) (Tripod.shape r s) := by
  apply (enumerate h₁).same (enumerate h₂)
  intro x hx y hy z hz
  obtain ⟨u,hu,ht,ha⟩ := chart ht ht'
  obtain ⟨v,hv,hs,hb⟩ := chart hs hs'
  have he := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp signed _ hx)
    _ hy) _ hz
  exact agree he hu hv ha hb (area_at ht h₁.law ..) (area_at hs h₂.law ..)

end TripodOrder

end System

open ShortAsym

theorem order_tripods : SameOrder (Tripod.shape g g) (Tripod.shape (h*h) h) :=
  System.TripodOrder.same golden.2.2 cubic.2.2 (by linarith [golden.1])
    golden.2.1 cubic.1 (by linarith [cubic.2.1])

end Directions.Critical
