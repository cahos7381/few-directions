/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.RealTower.TowerScale

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Rectangular boards in the small aspect ratio range. -/

namespace Boundary

namespace Tower

namespace Uniform

variable {n r k m : ℕ} {x : ℝ}

def segment (k : ℕ) : Finset ℝ := (range k).image Nat.cast

theorem segment_card (k : ℕ) : (segment k).card = k := by
  rw [segment,card_image_of_injective _ Nat.cast_injective,card_range]

theorem segment_mem : x ∈ segment k ↔ ∃ i<k, (i:ℝ)=x := by
  simp only [segment,mem_image,mem_range]

theorem short_directions (k r : ℕ) :
    (angles (board (segment k) r)).image Neg.neg ⊆ segment (2*max k r) := by
  have ha {a : ℕ} (h : a<r-1) :
      -angle (row a - apex 2) ∈ segment (2*max k r) := by
    refine segment_mem.mpr ⟨2*a,by omega,?_⟩
    simp [angle]
    ring
  have hb {x : ℝ} (hx : x∈segment k) :
      -angle (apex 2 - (x:ℂ)) ∈ segment (2*max k r) := by
    obtain ⟨i,hi,rfl⟩ := segment_mem.mp hx
    refine segment_mem.mpr ⟨2*i,by omega,?_⟩
    simp [angle]
    ring
  have hc {a : ℕ} {x : ℝ} (h : a<r-1) (hx : x∈segment k) :
      -angle (row a - (x:ℂ)) ∈ segment (2*max k r) := by
    obtain ⟨i,hi,rfl⟩ := segment_mem.mp hx
    exact segment_mem.mpr ⟨i+a,by omega,by simp [angle]⟩
  intro t ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨z,hz,w,hw,hne,rfl⟩ := mem_angles.mp hu
  rcases mem_board.mp hz with rfl|⟨x,hx,rfl⟩|⟨i,hi,rfl⟩ <;>
    rcases mem_board.mp hw with rfl|⟨y,hy,rfl⟩|⟨j,hj,rfl⟩
  · exact (hne rfl).elim
  · exact hb hy
  · rw [neg_swap]
    exact ha hj
  · rw [neg_swap]
    exact hb hx
  · exact (hne rfl).elim
  · rw [neg_swap]
    exact hc hj hx
  · exact ha hi
  · exact hc hi hy
  simp at hne

theorem short_card (k r : ℕ) :
    (angles (board (segment k) r)).card ≤ 2*max k r := by
  have h := card_le_card (short_directions k r)
  rwa [card_image_of_injective _ neg_injective,segment_card] at h

theorem short_cost (hr : 3 ≤ r) (hk : k < threshold 3 r) (hm : m ≤ 2*max k r + 1) :
    (↑(m-k-1) : ℝ) * (1 + Real.log (1+(k:ℝ)/r)) ≤ 8*↑(max k r) := by
  rcases le_total r k with h|h
  · have hu := log_from_power (n:=8) (k:=k) hr (by
      norm_num [threshold] at hk ⊢
      omega)
    rw [max_eq_left h] at hm ⊢
    have ht : (↑(m-k-1):ℝ) ≤ k := by exact_mod_cast (by omega : m-k-1 ≤ k)
    have hv : 1 + Real.log (1+(k:ℝ)/r) ≤ 8 := by norm_num at hu;linarith
    exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans (by linarith)
  have hu := log_from_power (n:=1) (k:=k) hr (by norm_num;omega)
  rw [max_eq_right h] at hm ⊢
  have ht : (↑(m-k-1):ℝ) ≤ 2*r := by exact_mod_cast (by omega : m-k-1 ≤ 2*r)
  have hv : 1 + Real.log (1+(k:ℝ)/r) ≤ 4 := by norm_num at hu;linarith
  exact (mul_le_mul_of_nonneg_left hv (by positivity)).trans (by linarith)

end Uniform

end Tower

end Boundary

end Directions.Critical
