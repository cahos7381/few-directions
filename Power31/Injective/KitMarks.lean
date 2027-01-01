/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitTangent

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

abbrev Bound (D : Kit x L) (c : labels x L → ℝ) := HeavyBound (whenAt x L) c D.W

theorem Locked.edge (hl : D.Locked D.W S p q)
    (hd : tangent x L A U c) (hS : S ≠ 0)
    (hb : D.Bound c (shrinkFactor D.g * |S|) H) (Z : ℝ) :
    EdgeBound (along x L) (display (high x L) Z S) (fun i => S*A i) U H p q := by
  obtain ⟨a,ha,he,ht⟩ := hl
  unfold EdgeBound
  rw [hd.edge hS he (D.drawn.sec he) Z,abs_mul]
  exact mul_le_mul (speed_diff p q) (hb a ha ht) (abs_nonneg _) (by norm_num)

theorem Rack.marks (hf : D.Rack D.W Z S Y f)
    (hd : tangent x L A U c) (hH : 0 ≤ H)
    (hb : D.Bound c (shrinkFactor D.g * |S|) H)
    (p : people x L) (hp : p ∈ Y) :
    MarkBound (gaugeA (along x L) (fun i => S*A i) (f 0) (f 1))
      (gaugeB (along x L) (display (high x L) Z S) (fun i => S*A i) U (f 0) (f 1))
      (targetCost D.g*H) p := by
  have hframe : MarkFrame (along x L) (display (high x L) Z S) (fun i => S*A i)
      U D.w f D.c D.g H :=
    ⟨D.centers,D.drawn.along_injective _,bounded,hf.box,fun i j hij =>
      (hf.pairs i j hij).edge hd hf.nonzero hb Z⟩
  apply hframe.target hH
  obtain ⟨i,j,k,hij,hik,hjk,he⟩ := hf.sees p hp
  refine ⟨i,j,k,hij,hik,hjk,?_⟩
  intro l hl
  obtain ⟨hv,hs⟩ := he l hl
  refine ⟨hs.edge hd hf.nonzero hb Z,?_⟩
  rw [display_sec]
  exact hv.2.abs_le_one D.centers.scale.pos

theorem meeting_bound (D : Kit x L) (hd : tangent x L A U c) (ha : a ∈ D.W)
    (ht : (D.start:ℝ) < |whenAt x L a|) (hH : 0 ≤ H)
    (hb : D.Bound c (shrinkFactor D.g * |whenAt x L a|) H) :
    |c a| ≤ growthFactor D.g D.gap * H := by
  obtain ⟨p,q,f,hg,he,hf⟩ := D.meeting ha ht
  have hs := D.drawn.sec he
  have hm := hf.marks hd hH hb
  have hs' :
      |secTime (along x L) (display (high x L) (exposed a p) (whenAt x L a)) p q| ≤ 1 := by
    rw [display_sec,hs,div_self hf.nonzero,abs_one]
  have hu := mark_edge_bound (hm p (by simp)) (hm q (by simp)) hs'
  rw [markEdge_gauge (D.drawn.along_injective L),hd.edge hf.nonzero he hs,abs_mul] at hu
  have hval : |c a| ≤ 4*targetCost D.g*H/D.gap := by
    apply (le_div_iff₀' D.gap_pos).mpr
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right hg (abs_nonneg _)).trans hu
  rw [← div_mul_eq_mul_div] at hval
  unfold growthFactor
  linarith only [hval,hH]

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
