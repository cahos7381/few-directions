module

public import Directions.Rotation.Volterra27Shape

/-!
# The CDF order for outer portions of a quantile law
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Directions.Volterra

open Slab Trace

variable {f g : ℝ → ℝ} {m x y a b s : ℝ}
variable {p n K : Measure ℝ} [IsFiniteMeasure p] [IsFiniteMeasure n] [IsFiniteMeasure K]

theorem full_left (h : Within p a b) (hs : b ≤ s) : p.real (Iic s) = mass p := by
  have hh := halves p s
  rwa [right_zero h hs, add_zero] at hh

theorem full_right (h : Within p a b) (hs : s < a) : p.real (Ioi s) = mass p := by
  have hh := halves p s
  rwa [left_zero h hs, zero_add] at hh

theorem within_of_le {p K : Measure ℝ} (hk : Within K a b) (hp : p ≤ K) :
    Within p a b :=
  Filter.Eventually.filter_mono (ae_mono hp) hk

omit [IsFiniteMeasure p] in
theorem Shape.pos_outer (h : Shape f g) (hm : m ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (0:ℝ) 1) (hp : p ≤ posTail f m) (s : ℝ) :
    Outer p (posTail f x) (Ioi s) := by
  rcases lt_or_ge s (f (1-x)) with hs | hs
  · exact .inr (full_right (h.positive_side (le_refl x)) hs)
  have hle : p ≤ upper f 0 := hp.trans (by
    rw [upper,portion_add h.mono.measurable (sub_nonneg.mpr hm.2) (sub_le_self _ hm.1)]
    exact Measure.le_add_right le_rfl)
  have hreal : p.real (Ioi s) ≤ (upper f 0).real (Ioi s) :=
    ENNReal.toReal_mono (measure_lt_top _ _).ne (hle _)
  have hw : Within (portion f 0 (1-x)) (f 0) (f (1-x)) :=
    portion_support h.mono.measurable fun _ hu => ⟨h.mono hu.1.le,h.mono hu.2⟩
  rw [upper,portion_add h.mono.measurable (sub_nonneg.mpr hx.2) (sub_le_self _ hx.1),
    measureReal_add_apply,right_zero hw hs,add_zero] at hreal
  exact .inl hreal

omit [IsFiniteMeasure n] in
theorem Shape.neg_outer (h : Shape f g) (hm : m ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hn : n ≤ negTail g m) (s : ℝ) :
    Outer n (negTail g y) (Iic s) := by
  rcases lt_or_ge s (-g (1-y)) with hs | hs
  · have hle : n ≤ lower g 0 := hn.trans (by
      rw [lower,portion_add (f := fun u => -g u) h.mono'.measurable.neg
        (sub_nonneg.mpr hm.2) (sub_le_self _ hm.1)]
      exact Measure.le_add_right le_rfl)
    have hreal : n.real (Iic s) ≤ (lower g 0).real (Iic s) :=
      ENNReal.toReal_mono (measure_lt_top _ _).ne (hle _)
    have hw : Within (portion (fun u => -g u) 0 (1-y)) (-g (1-y)) (-g 0) :=
      portion_support (f := fun u => -g u) h.mono'.measurable.neg fun _ hu =>
        ⟨neg_le_neg (h.mono' hu.2),neg_le_neg (h.mono' hu.1.le)⟩
    rw [lower,portion_add (f := fun u => -g u) h.mono'.measurable.neg
      (sub_nonneg.mpr hy.2) (sub_le_self _ hy.1),measureReal_add_apply,
      left_zero hw hs,add_zero] at hreal
    exact .inl hreal
  exact .inr (full_left (h.negative_side (le_refl y)) hs)

theorem Shape.clipping (h : Shape f g) (hm : m ∈ Icc (0:ℝ) 1)
    (hp : p ≤ posTail f m) (hn : n ≤ negTail g m)
    (hx : x ∈ Icc (0:ℝ) m) (hy : y ∈ Icc (0:ℝ) m)
    (hxy : x+y = 2*mass p + 2*mass n) (hd : |x-y| ≤ 1-m)
    (hx' : 2*mass p ≤ x ∨ x = y+(1-m)) (hy' : 2*mass n ≤ y ∨ y = x+(1-m)) :
    Clipping p n (posTail f x) (negTail g y) (middle f g m) := by
  have h₁ := pos_mass h.mono hx.1
  have h₂ := neg_mass h.mono' hy.1
  have h₃ := h.middle_mass hm
  have h₄ := abs_le.mp hd
  refine ⟨by linarith,by linarith [h₄.2],by linarith [h₄.1],?_,?_,
    h.neg_outer hm ⟨hy.1,hy.2.trans hm.2⟩ hn,h.pos_outer hm ⟨hx.1,hx.2.trans hm.2⟩ hp,?_,?_⟩
  · exact hx'.imp (fun _ => by linarith) (fun _ => by linarith)
  · exact hy'.imp (fun _ => by linarith) (fun _ => by linarith)
  · intro s
    rcases lt_or_ge s (f (1-m)) with hs|hs
    · exact .inl (left_zero (within_of_le (h.positive_side (le_refl m)) hp) hs)
    exact .inr ⟨full_left (h.negative_side hy.2) ((h.order_at hm.2).trans hs),
      full_left (h.mid hm.2) hs⟩
  · intro s
    rcases lt_or_ge s (-g (1-m)) with hs|hs
    · exact .inr ⟨full_right (h.positive_side hx.2) (hs.trans_le (h.order_at hm.2)),
        full_right (h.mid hm.2) hs⟩
    exact .inl (right_zero (within_of_le (h.negative_side (le_refl m)) hn) hs)

end Directions.Volterra
