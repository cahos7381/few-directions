module

public import Directions.Occupancy.HullWindows

/-!
# Parallel edges of a strictly convex polygon point in opposite directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

variable {S : Finset ℂ} {i j k : ℕ} {u v w : ℂ} {I : Finset ℕ}

theorem det_cross (u v w : ℂ) : u.re * det v w - v.re * det u w = -w.re * det u v := by
  unfold det
  ring

theorem trans (hu : u.re ≠ 0) (hv : det u v = 0) (hw : det u w = 0) : det v w = 0 := by
  apply mul_left_cancel₀ hu
  simpa only [hv,hw,mul_zero,sub_zero] using det_cross u v w

namespace Polygon

variable (a : Polygon S)

def edge (i : ℕ) := a.v (i+1) - a.v i

theorem edge_re (hi : i+1 < S.card) : (a.edge i).re ≠ 0 := by
  rw [edge,sub_re]
  exact sub_ne_zero.mpr (fun he => a.ne (Nat.lt_succ_self _) hi
    (a.sep (a.mem _ (by omega)) (a.mem _ hi) he.symm))

theorem cross (i j : ℕ) :
    (a.edge i).re * turn (a.v j) (a.v (j+1)) (a.v i) +
    (a.edge j).re * turn (a.v i) (a.v (i+1)) (a.v (j+1)) =
    ((a.v (j+1)).re-(a.v i).re)*det (a.edge i) (a.edge j) := by
  simp only [edge,turn,det,sub_re,sub_im]
  ring

theorem opposite (hl : i < j) (hj : j+1 < S.card) (he : det (a.edge i) (a.edge j) = 0) :
    (a.edge i).re * (a.edge j).re < 0 := by
  have h₁ : 0 < turn (a.v j) (a.v (j+1)) (a.v i) := by
    rw [←cycle]
    exact a.oriented _ _ _ hl (by omega) hj
  have h₂ := a.oriented i (i+1) (j+1) (by omega) (by omega) hj
  have h := a.cross i j
  rw [he,mul_zero] at h
  apply lt_of_mul_lt_mul_right _ h₂.le
  have hn := mul_pos (sq_pos_of_ne_zero (a.edge_re (by omega : i+1 < S.card))) h₁
  nlinarith [congrArg ((a.edge i).re * ·) h]

theorem opposite' (hi : i+1 < S.card) (hj : j+1 < S.card)
    (hn : i ≠ j) (he : det (a.edge i) (a.edge j) = 0) :
    (a.edge i).re * (a.edge j).re < 0 := by
  rcases lt_or_gt_of_ne hn with h|h
  · exact a.opposite h hj he
  rw [mul_comm]
  apply a.opposite h hi
  unfold det at *
  linarith

theorem parallel_le (hI : ∀ i ∈ I, i+2 < S.card) (hi : i ∈ I) :
    (I.filter fun j => det (a.edge i) (a.edge j) = 0).card ≤ 2 := by
  by_contra! h
  obtain ⟨u,hu,v,hv,w,hw,huv,huw,hvw⟩ := two_lt_card.mp h
  have h0 := a.edge_re (by have := hI _ hi;omega : i+1 < S.card)
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  obtain ⟨hw,hw'⟩ := mem_filter.mp hw
  have h₁ (j) (hj : j ∈ I) : j+1 < S.card := by have := hI j hj;omega
  have h₂ := a.opposite' (h₁ u hu) (h₁ v hv) huv (trans h0 hu' hv')
  have h₃ := a.opposite' (h₁ u hu) (h₁ w hw) huw (trans h0 hu' hw')
  have h₄ := a.opposite' (h₁ v hv) (h₁ w hw) hvw (trans h0 hv' hw')
  have hn := mul_pos_of_neg_of_neg h₂ h₃
  have hl := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a.edge u).re) h₄.le
  linarith

end Polygon

end Corners

end Directions
