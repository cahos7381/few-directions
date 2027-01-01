/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitLoss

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
open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {Z S : ℝ}

namespace Kit
variable {D : Kit x L} {n : ℕ}

variable {W : Set (labels x L)} {Y : Set (people x L)} {C : Fin 6 → Finset (people x L)}
  {i₀ i₁ i₂ : Fin 6} {f : Fin 6 → people x L}

variable {A U : people x L → ℝ} {c : labels x L → ℝ} {H R : ℝ}

variable {δ ε : ℝ}

abbrev midY (D : Kit x L) (n : ℕ) :=
  display (high x L) (D.offset (D.middle n)) (D.middle n)

theorem mid_edge (hd : D.middle_tangent n A U c) (he : joins x L p q a) :
    markEdge (along x L) (D.midY n) A U p q = (along x L p-along x L q)*c a := by
  rw [markEdge,midY,display_sec,D.drawn.sec he]
  exact hd p q a he

theorem mid_small (hv : D.valid (D.middle n) p q) :
    |secTime (along x L) (D.midY n) p q| ≤ 1 := by
  rw [midY,display_sec]
  exact hv.2.abs_le_one D.centers.scale.pos

theorem in_box_bound (h : D.Stage n) (hc : D.Central n C) (hg : D.Control n A U H)
    {i : Fin 6} (hp : p ∈ C i) : MarkBound A U H p :=
  hg p (hc.good i p hp) (by linarith only [low_in_pool h hc hp,h.middle_pos])

theorem repeat_slope (h : D.Stage n) (hc : D.Central n C) (hd : D.middle_tangent n A U c)
    (hg : D.Control n A U H) (hδ : 0 < δ) {i : Fin 6}
    (hq : q ∈ C i) (hr : r ∈ C i) (he : joins x L p q a) (he' : joins x L p r a)
    (hv : D.valid (D.middle n) p q) (hgap : δ < |along x L q-along x L r|) :
    |c a| ≤ 4*H/δ := by
  have hne : q ≠ r := by
    intro hh
    rw [hh,sub_self,abs_zero] at hgap
    exact hδ.not_ge hgap.le
  have hqr := D.drawn.join he he' hne
  have ht : |secTime (along x L) (D.midY n) q r| ≤ 1 := by
    have hm := mid_small hv
    rwa [secTime_concurrent (D.drawn.along_injective L) hne
      (show secTime (along x L) (D.midY n) p q = secTime (along x L) (D.midY n) p r by
        rw [midY,display_sec,display_sec,D.drawn.sec he,D.drawn.sec he'])]
  have hm := mark_edge_bound (in_box_bound h hc hg hq) (in_box_bound h hc hg hr) ht
  rw [mid_edge hd hqr,abs_mul] at hm
  exact (le_div_iff₀' hδ).mpr ((mul_le_mul_of_nonneg_right hgap.le (abs_nonneg _)).trans hm)

theorem passing (h : D.Stage n) (hc : D.Central n C) (hd : D.middle_tangent n A U c)
    (hg : D.Control n A U H) (hb : D.Bound c (D.outer n) R) (hδ : 0 < δ)
    (hp : |high x L p| ≤ 13*n) (hs : p ∉ D.lost n C δ)
    (i : Fin 6) (hv : ∀ q ∈ C i, p ≠ q ∧ D.valid (D.middle n) p q) :
    ∃ q ∈ C i, EdgeBound (along x L) (D.midY n) A U (max R (4*H/δ)) p q := by
  have hf (q) (hq : q ∈ C i) (a : labels x L) (he : joins x L p q a)
      (ha : |c a| ≤ max R (4*H/δ)) :
      ∃ q ∈ C i, EdgeBound (along x L) (D.midY n) A U (max R (4*H/δ)) p q := by
    refine ⟨q,hq,?_⟩
    rw [EdgeBound,mid_edge hd he,abs_mul]
    exact mul_le_mul (speed_diff _ _) ha (abs_nonneg _) (by norm_num)
  by_contra hn
  apply hs
  refine mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨h.inner hp,?_,?_⟩⟩
  · intro q hq
    obtain ⟨a,he⟩ := D.drawn.edges (hv q hq).1
    have hv' := (hv q hq).2
    refine ⟨a,(tags_iff h.ranges).mpr ⟨(hit h (center h) hv' he).2,?_⟩,he⟩
    intro ha
    apply hn
    have ht : |whenAt x L a| ≤ D.outer n := by
      rw [D.outer_formula,←D.drawn.sec he]
      have ht := hv'.smaller D.centers.scale.pos h.middle_pos.ne'
      rw [abs_of_pos h.middle_pos] at ht
      exact ht.le.trans (le_mul_of_one_le_left h.middle_pos.le D.min_window)
    exact hf q hq a he (le_max_of_le_left (hb a ha ht))
  intro a _ q hq r hr he he'
  exact le_of_not_gt (fun hh => hn <| hf q hq a he <| le_max_of_le_right
    (repeat_slope h hc hd hg hδ hq hr he he' (hv q hq).2 hh))

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
