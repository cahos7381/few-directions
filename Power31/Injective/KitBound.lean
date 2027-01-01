/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitPass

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

def expense (D : Kit x L) (H R δ : ℝ) := lineCost D.g*(max R (4*H/δ) + H)

theorem bounded_mark (h : D.Stage n) (hc : D.Central n C) (hd : D.middle_tangent n A U c)
    (hg : D.Control n A U H) (hb : D.Bound c (D.outer n) R) (hδ : 0 < δ)
    (hp : |high x L p| ≤ 13*n) (hs : p ∉ D.lost n C δ) :
    MarkBound A U (D.expense H R δ) p := by
  obtain ⟨i,j,k,hij,hik,hjk,hop⟩ := D.centers.opposite bounded hc.box (h.mid_aim hp)
  have pass := passing h hc hd hg hb hδ hp hs
  obtain ⟨a,ha,ea⟩ := pass i (hop i (.inl rfl))
  obtain ⟨b,hb',eb⟩ := pass j (hop j (.inr (.inl rfl)))
  obtain ⟨e,he,ee⟩ := pass k (hop k (.inr (.inr rfl)))
  have gap := D.centers.triple_gap hij hik hjk (bounded a) (bounded b) (bounded e)
    (hc.box i a ha) (hc.box j b hb') (hc.box k e he)
  exact marks_three_anchors (D.drawn.along_injective L) D.centers.scale.pos
    (hc.between hij ha hb').2.1 (hc.between hik ha he).2.1 (speed_diff p b) (speed_diff p e)
    gap (in_box_bound h hc hg ha) (in_box_bound h hc hg hb') (in_box_bound h hc hg he)
    ea eb ee (mid_small (hop i (.inl rfl) a ha).2)
    (mid_small (hop j (.inr (.inl rfl)) b hb').2)
    (mid_small (hop k (.inr (.inr rfl)) e he).2)

abbrev macro_tangent (x : State B) (L : ℝ) (n : ℕ) :=
  Tangent (along x L) (fun k => whenAt x L k / n) (joins x L)

def Governed (D : Kit x L) (n : ℕ) (R : ℝ) (A U : people x L → ℝ)
    (c : labels x L → ℝ) : Prop :=
  D.middle_tangent n A U c ∧ D.Control n A U (windowCost D.g*R) ∧
    D.Bound c (D.outer n) R

theorem Governed.macro (h : D.Governed n R A U c) :
    macro_tangent x L n (fun i => A i/windowScale D.g) U c := h.1.shrink_display

theorem Governed.error (hg : D.Governed n R A U c)
    (h : D.Stage n) (hc : D.Central n C) (hδ : 0 < δ)
    (hp : |high x L p| ≤ 13*n) (hs : p ∉ D.lost n C δ) :
    MarkBound (fun i => A i/windowScale D.g) U (D.expense (windowCost D.g*R) R δ) p := by
  have h₀ := bounded_mark h hc hg.1 hg.2.1 hg.2.2 hδ hp hs
  refine ⟨?_,h₀.2⟩
  rw [abs_div,abs_of_pos (one_pos.trans_le D.min_window)]
  exact (div_le_self (abs_nonneg _) D.min_window).trans h₀.1

theorem governed (D : Kit x L) :
    ∃ R, 1 ≤ R ∧ ∀ᶠ n : ℕ in atTop, ∀ (A U : people x L → ℝ) (c : labels x L → ℝ),
      tangent x L A U c → D.Bound c n 1 → ∃ a b, D.Governed n R a b c := by
  obtain ⟨R,hR,hr⟩ := D.uniform_enlargement (windowScale D.g^2)
  refine ⟨R,hR,?_⟩
  filter_upwards [D.stages,eventually_ge_atTop D.start] with n h hn A U c hd hb
  have h₀ := hr A U c hd (n:ℝ) 1 (by exact_mod_cast hn) one_pos.le hb
  rw [mul_one] at h₀
  obtain ⟨a,b,he,hf⟩ := h.window hd (zero_le_one.trans hR) h₀
  exact ⟨a,b,he,hf,h₀⟩

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
