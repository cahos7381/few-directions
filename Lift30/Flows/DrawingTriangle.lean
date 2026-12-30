/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Flows.DrawingProbability
public import Lift30.Flows.FlowDistinct

/-!
# A positive mass of bounded exchange triangles
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank

open MeasureTheory Topology Function Average Paths
namespace Drawing

open Projection
variable {B : ℝ}

variable {P : ℕ → Finset ℂ} {h : Boards P B} {φ : ℕ → ℕ}
  {ν : ProbabilityMeasure (State B)}


def triangleAt (z l r : ℤ) : Set (State B) :=
  {x | (system B).Swap x 0 0 1 ∧ (system B).Swap x l 0 z ∧ (system B).Swap x r 1 z}

def triangles (L : ℕ) : Set (State B) :=
  ⋃ z ∈ (↑(Tail.axis (2*L+1)) : Set ℤ), ⋃ l ∈ (↑(Tail.axis L) : Set ℤ),
    ⋃ r ∈ (↑(Tail.axis L) : Set ℤ), triangleAt z l r

theorem swap_closed (t i k : ℤ) :
    IsClosed {x : State B | (system B).Swap x t i k} := by
  let D := {a : (ℤ × ℤ) × (ℤ × ℤ) |
    (a.1.1 < a.1.2 ∧ a.2.2 < a.2.1) ∨ (a.1.2 < a.1.1 ∧ a.2.1 < a.2.2)}
  exact (isClosed_discrete D).preimage
    (((continuous_rank t i).prodMk (continuous_rank t k)).prodMk
      ((continuous_rank (t+1) i).prodMk (continuous_rank (t+1) k)))

theorem triangles_closed (L : ℕ) : IsClosed (triangles (B := B) L) :=
  (Tail.axis (2*L+1)).finite_toSet.isClosed_biUnion fun z _ =>
    (Tail.axis L).finite_toSet.isClosed_biUnion fun l _ =>
    (Tail.axis L).finite_toSet.isClosed_biUnion fun r _ =>
    (swap_closed 0 0 1).inter ((swap_closed l 0 z).inter (swap_closed r 1 z))

theorem Sheet.of_triangle (S : Sheet B) (w : Tail.Window) {L : ℕ}
    (hs : TriSite S.points L w.1 w.2) : S.state w ∈ triangles L := by
  obtain ⟨i,k,z,hi,ha,hb,l,r,hl,hr,hu,hv⟩ := hs
  let y := rank S.points w.1 z - w.2
  have ht (b : ℤ) : S.board.tag w (rank S.points w.1 b - w.2) = b :=
    S.board.tag_rank w.1 w.2 b
  have h0 := ht i
  have h1 := ht k
  rw [ha,sub_self] at h0
  rw [hb,add_sub_cancel_left] at h1
  have h2 : S.board.tag w y = z := ht z
  have hd : (system B).Swap (S.state w) (l-w.1) 0 y := by
    rw [S.swap_iff,h0,h2,add_sub_cancel]
    exact hu
  have hy := Flow.swap_distance hd
  rw [zero_sub,abs_neg] at hy
  apply Set.mem_iUnion₂.mpr
  refine ⟨y,?_,Set.mem_iUnion₂.mpr ⟨l-w.1,?_,Set.mem_iUnion₂.mpr ⟨r-w.1,?_,?_,hd,?_⟩⟩⟩
  · simp only [mem_coe,Tail.axis,mem_Icc,← abs_le]
    omega
  · simpa only [mem_coe,Tail.axis,mem_Icc,← abs_le] using hl
  · simpa only [mem_coe,Tail.axis,mem_Icc,← abs_le] using hr
  · rw [S.swap_iff,add_zero,h0,h1]
    exact hi
  · rw [S.swap_iff,h1,h2,add_sub_cancel]
    exact hv

theorem Weak.triangles_mass (e : Weak h φ ν) :
    ∃ L : ℕ, 0 < (ν : Measure (State B)).real (triangles L) := by
  obtain ⟨L,C,hC,ht⟩ := h.triangles
  refine ⟨L,lt_of_lt_of_le (by positivity : (0:ℝ) < 1/C) <| e.closed_lower (triangles_closed L) ?_⟩
  filter_upwards [ht] with n hn
  have hx := (box_pos h n).card_pos
  rw [run_mass h n (triangles_closed L).measurableSet,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul,box_card,mul_comm _ (C:ℝ)]
  norm_cast
  refine hn.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro w hw
  obtain ⟨hw,ht⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hw,(sheet h n).of_triangle w ht⟩

end Drawing

end Directions.BandGap.Lift.Rank
