/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.KitMeeting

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

abbrev middle (D : Kit x L) (n : ℕ) := windowScale D.g*n
abbrev outer (D : Kit x L) (n : ℕ) := windowScale D.g^2*n
abbrev offset (D : Kit x L) (S : ℝ) := -D.c*S

theorem Stage.middle_pos (h : D.Stage n) : 0 < D.middle n :=
  mul_pos (one_pos.trans_le D.min_window) h.pos

theorem Stage.outer_pos (h : D.Stage n) : 0 < D.outer n :=
  mul_pos (one_pos.trans_le D.min_square) h.pos

theorem Stage.mid_aim (h : D.Stage n) (hp : |high x L p| ≤ 13*n) :
    D.aim (D.offset (D.middle n)) (D.middle n) p := by
  right
  rw [offset,neg_mul,←zero_sub]
  apply shifted_target (Z:=0) (R:=(n:ℝ)) h.middle_pos (by rw [sub_zero]; exact hp)
  unfold middle
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right D.centers.scale.windowScale_bounds.2 h.pos.le

theorem Stage.out_aim (h : D.Stage n) (hp : |high x L p| ≤ 13*D.middle n) :
    D.aim (D.offset (D.outer n)) (D.outer n) p := by
  right
  rw [offset,neg_mul,←zero_sub]
  apply shifted_target (Z:=0) (R:=D.middle n) h.outer_pos (by rw [sub_zero]; exact hp)
  have ht := mul_le_mul_of_nonneg_right D.centers.scale.windowScale_bounds.2 h.middle_pos.le
  unfold outer middle at *
  linarith only [ht]

theorem low_in_pool (h : D.Stage n) (H : Pools D n (D.offset (D.middle n)) (D.middle n) C)
    {i : Fin 6} (hp : p ∈ C i) : |high x L p| ≤ 3*D.middle n := by
  have hm := box_range (D:=D) h.middle_pos.ne' (H.box i p hp)
  have hz : |D.offset (D.middle n)| ≤ D.middle n := by
    rw [offset,abs_mul,abs_neg,abs_of_pos h.middle_pos]
    exact mul_le_of_le_one_left h.middle_pos.le D.centers.scale.center
  rw [abs_of_pos h.middle_pos] at hm
  have hv := abs_add_le (high x L p-D.offset (D.middle n)) (D.offset (D.middle n))
  rw [sub_add_cancel] at hv
  linarith only [hv,hm,hz]

theorem cover_in_pool (h : D.Stage n) (H : Pools D n (D.offset (D.middle n)) (D.middle n) C)
    {i : Fin 6} (hp : p ∈ C i) (hq : q ∈ C i) : frame x L D.W {p,q} := by
  have aim : ∀ z ∈ C i, D.aim (D.offset (D.outer n)) (D.outer n) z :=
    fun z hz => h.out_aim (by linarith only [low_in_pool h H hz,h.middle_pos])
  obtain ⟨f,hf⟩ := select_good h (wider h) (aim p hp) (aim q hq) (aim p hp)
    (H.good i p hp) (H.good i q hq) (H.good i p hp)
  exact hf.marked (by rw [Set.pair_subset_iff]; simp) (fun _ h _ => h)

end Kit

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
