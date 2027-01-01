/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitGrow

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

theorem outer_formula (D : Kit x L) (n : ℕ) :
    D.outer n = windowScale D.g * D.middle n := by rw [outer,middle,sq,mul_assoc]

theorem Stage.ref_pair (h : D.Stage n) :
    ∃ p q, D.Good n p ∧ D.Good n q ∧ D.g ≤ |along x L q-along x L p| ∧
      |high x L p| ≤ 13*D.middle n ∧ |high x L q| ≤ 13*D.middle n := by
  obtain ⟨C,hC⟩ := pools h (center h)
  have hn (i) : (C i).Nonempty := card_pos.mp (lt_of_lt_of_le
    (Nat.mul_pos (by decide) h.wide) (hC.size i))
  obtain ⟨p,hp⟩ := hn 0
  obtain ⟨q,hq⟩ := hn 1
  exact ⟨p,q,hC.good _ _ hp,hC.good _ _ hq,(hC.between (by decide) hq hp).2.1,
    by linarith only [low_in_pool h hC hp,h.middle_pos],
    by linarith only [low_in_pool h hC hq,h.middle_pos]⟩

theorem Stage.outer_height (h : D.Stage n) (hp : |high x L p| ≤ 13*D.middle n) :
    |display (high x L) (D.offset (D.outer n)) (D.outer n) p-D.c| ≤ D.g/16 := by
  rw [offset,neg_mul,←zero_sub]
  apply shifted_target (Z:=0) (R:=D.middle n) h.outer_pos (by rw [sub_zero]; exact hp)
  rw [D.outer_formula,mul_right_comm]
  exact mul_le_mul_of_nonneg_right D.centers.scale.windowScale_bounds.2 h.middle_pos.le

abbrev middle_tangent (D : Kit x L) (n : ℕ) :=
  Tangent (along x L) (fun k => whenAt x L k / D.middle n) (joins x L)

def Control (D : Kit x L) (n : ℕ) (A U : people x L → ℝ) (H : ℝ) : Prop :=
  ∀ p, D.Good n p → |high x L p| ≤ 13*D.middle n → MarkBound A U H p

theorem Stage.window (h : D.Stage n) (hd : tangent x L A U c)
    (hH : 0 ≤ H) (hbound : D.Bound c (D.outer n) H) :
    ∃ a b, D.middle_tangent n a b c ∧ D.Control n a b (windowCost D.g*H) := by
  obtain ⟨p,q,hp',hq',hgap,hp,hq⟩ := h.ref_pair
  let y := display (high x L) (D.offset (D.outer n)) (D.outer n)
  let A₀ := fun i => D.outer n*A i
  let a := gaugeA (along x L) A₀ p q
  let b := gaugeB (along x L) y A₀ U p q
  have h₀ : Tangent (along x L) (fun k => whenAt x L k/D.outer n) (joins x L) a b c :=
    (hd.display_scale h.outer_pos.ne').gauge (display_equation D.edge_eq _ _) p q
  have h₁ : D.middle_tangent n (fun i => a i/windowScale D.g) b c := by
    rw [D.outer_formula] at h₀
    exact h₀.shrink_display
  refine ⟨_,_,h₁,?_⟩
  intro i hi' hi
  have hy : |y i-y p| ≤ 2 := by
    have hv := abs_sub_le (y i) D.c (y p)
    rw [abs_sub_comm D.c (y p)] at hv
    unfold y at *
    linarith only [hv,h.outer_height hi,h.outer_height hp,D.centers.scale.small]
  have hb : D.Bound c (shrinkFactor D.g * |D.outer n|) H := by
    rw [abs_of_pos h.outer_pos]
    intro l hl hτ
    exact hbound l hl (hτ.trans (mul_le_of_le_one_left h.outer_pos.le
      (shrink_lt D.centers.scale.pos).le))
  obtain ⟨f,hf⟩ := select_good h (wider h) (h.out_aim hp) (h.out_aim hq) (h.out_aim hi)
    hp' hq' hi'
  have hm := hf.marks hd hH hb
  have ha : MarkBound a b (windowCost D.g*H) i := by
    unfold windowCost
    rw [mul_assoc]
    exact gauge_fixed_bound (mul_nonneg (targetCost_pos D.centers.scale.pos).le hH)
      D.centers.scale.pos hgap (hm p (by simp)) (hm q (by simp))
      (hm i (by simp)) (speed_diff i p) hy
  refine ⟨?_,ha.2⟩
  rw [abs_div,abs_of_pos (one_pos.trans_le D.min_window)]
  exact (div_le_self (abs_nonneg _) D.min_window).trans ha.1

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
