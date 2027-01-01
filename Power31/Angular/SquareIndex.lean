/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SquareHalo

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# From a near child to a valid ancestor and back
-/

variable {M b d w u v i j z x y l k L K B t r s : ℕ} {G E : Finset ℕ}
  {f g : ℕ → ℝ} {p : ℕ → ℕ → ℝ}


theorem parent_index (_hu : 0 < u) (hv : 0 < v) (h : v = L*u) (x : ℕ) :
    x/u ∈ bar ((x/v)*L) L := by
  have hL : 0 < L := Nat.pos_of_mul_pos_right (h ▸ hv)
  rw [cell_iff hL,Nat.div_div_eq_div_mul,Nat.mul_comm u L,←h]

theorem parent_bounds (_hu : 0 < u) (_hv : 0 < v) (h : v = L*u)
    (hj : j ∈ bar (i*L) L) : i*v ≤ j*u ∧ (j+1)*u ≤ (i+1)*v := by
  obtain ⟨hl,hr⟩ := mem_bar.mp hj
  rw [h,←Nat.mul_assoc,←Nat.mul_assoc (i+1),add_mul i 1,one_mul]
  exact ⟨Nat.mul_le_mul_right _ hl,Nat.mul_le_mul_right _ hr⟩

theorem parent_near (hu : 0 < u) (hv : 0 < v) (h : v = L*u)
    (hj : j ∈ bar (i*L) L) (hg : Near G u j) : Near G v i := by
  have hL : 0 < L := Nat.pos_of_mul_pos_right (h ▸ hv)
  have huv : u ≤ v := h.symm ▸ Nat.le_mul_of_pos_left _ hL
  obtain ⟨h₁,h₂⟩ := parent_bounds hu hv h hj
  obtain ⟨y,hy,h₃,h₄⟩ := hg
  simp only [add_mul,one_mul] at h₂
  rw [add_mul] at h₄
  exact ⟨y,hy,by omega,by rw [add_mul];omega⟩

theorem meets_nine (hi : 4 ≤ i) (hg : Near G v i) :
    (G ∩ bar ((i-4)*v) (9*v)).Nonempty := by
  obtain ⟨y,hy,h₁,h₂⟩ := hg
  rw [add_mul] at h₂
  have he : (i-4)*v+4*v = i*v := by rw [←add_mul,Nat.sub_add_cancel hi]
  exact ⟨y,mem_inter.mpr ⟨hy,mem_bar.mpr (by omega)⟩⟩

theorem child_inside (hu : 0 < u) (hv : 0 < v) (h : v = L*u)
    (hj : j ∈ bar (i*L) L) (hi : inside M v i) : inside M u j := by
  have hL : 0 < L := Nat.pos_of_mul_pos_right (h ▸ hv)
  have huv : u ≤ v := h.symm ▸ Nat.le_mul_of_pos_left _ hL
  obtain ⟨h₁,h₂⟩ := parent_bounds hu hv h hj
  obtain ⟨h₃,h₄⟩ := hi
  have h₅ := Nat.mul_le_mul_right v h₃
  simp only [add_mul,one_mul] at h₂
  rw [add_mul] at h₄
  exact ⟨Nat.le_of_mul_le_mul_right (by omega : 4*u ≤ j*u) hu,by rw [add_mul];omega⟩

theorem sub_nine (h : u = K*w) (hz : z ∈ bar ((j-4)*K) (9*K)) :
    bar (z*w) w ⊆ bar ((j-4)*u) (9*u) := by
  obtain ⟨hl,hr⟩ := mem_bar.mp hz
  intro y hy
  obtain ⟨h₁,h₂⟩ := mem_bar.mp hy
  have h₃ := Nat.mul_le_mul_right w (show z+1 ≤ (j-4)*K+9*K from hr)
  rw [add_mul,one_mul,add_mul, Nat.mul_assoc (j-4),Nat.mul_assoc 9,←h] at h₃
  exact mem_bar.mpr ⟨(show (j-4)*u ≤ z*w by rw [h,←Nat.mul_assoc];exact Nat.mul_le_mul_right _ hl).trans h₁,h₂.trans_le h₃⟩

theorem sub_valid (h : u = K*w) (hz : z ∈ bar ((j-4)*K) (9*K))
    (hj : inside M u j) : (z+1)*w ≤ M := by
  obtain ⟨hl,hr⟩ := mem_bar.mp hz
  obtain ⟨h₁,h₂⟩ := hj
  have hh : (j-4)*K+9*K=(j+5)*K := by rw [←add_mul,show j-4+9=j+5 by omega]
  rw [hh] at hr
  exact (Nat.mul_le_mul_right w hr).trans (by rwa [Nat.mul_assoc,←h])

theorem child_close (hj : 4 ≤ j) (hg : Near G u j)
    (hy : y ∈ bar ((j-4)*u) (9*u)) : CloseTo G (8*u) y := by
  obtain ⟨x,hx,h₁,h₂⟩ := hg
  obtain ⟨h₃,h₄⟩ := mem_bar.mp hy
  rw [add_mul] at h₂
  have he : (j-4)*u+4*u = j*u := by rw [←add_mul,Nat.sub_add_cancel hj]
  exact ⟨x,hx,by omega,by omega⟩

theorem child_cost (hf : Monotone f) (hw : 0 < w) (_hu : 0 < u) (hwu : w ≤ u)
    (h : u = K*w) (hj : inside M u j) (hg : Near G u j)
    (hz : z ∈ bar ((j-4)*K) (9*K)) (hx : x/u=j) :
    w * nine f w z ^ 2 ≤ forward M u (further M G f w u) x := by
  rw [forward,hx,ite_eq_left hj]
  have hsub := sub_nine h hz
  refine le_trans (b:=∑ _y ∈ bar (z*w) w, nine f w z ^ 2)
    (by simp) (le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      (fun y _ _ => further_nonneg hwu M G f y)))
  apply sum_le_sum
  intro y hy
  have he := (cell_iff hw).mp hy
  by_cases hn : Near G w z
  · have hcost : paint M G f w y = nine f w z ^ 2 := by
      rw [paint,he,ite_eq_left ⟨sub_valid h hz hj,hn⟩]
    rw [further,hcost]
    exact le_add_of_nonneg_right (sub_nonneg.mpr (halo_mono G y (by omega)))
  have hfar : ¬CloseTo G w y := fun hc => hn (he ▸ near_of_close hc hw)
  have hclose := child_close hj.1 hg (hsub hy)
  rw [further,halo,ite_eq_left hclose,halo,ite_eq_right hfar,sub_zero]
  exact (pow_le_one₀ (nine_nonneg ..) (flat_one hf _ _)).trans
    (le_add_of_nonneg_left (paint_nonneg ..))

end Directions.BandGap.Lift.Polar
