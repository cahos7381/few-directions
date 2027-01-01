/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.RealTower.TowerUniform

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Interpolation between consecutive dyadic grids. -/

namespace Boundary

namespace Tower

namespace Uniform

variable {n r s t k m : ℕ} {A B : Finset ℝ}

theorem layers_incr (n : ℕ) (A B : Finset ℝ) :
    (layers 2 B n \ layers 2 A n).card ≤ n * (B \ A).card := by
  have h : layers 2 B n \ layers 2 A n ⊆ layers 2 (B \ A) n := by
    intro z hz
    obtain ⟨hu,hv⟩ := mem_sdiff.mp hz
    obtain ⟨j,hj,x,hx,rfl⟩ := mem_layers.mp hu
    exact mem_layers.mpr ⟨j,hj,x,mem_sdiff.mpr
      ⟨hx,fun h => hv (mem_layers.mpr ⟨j,hj,x,h,rfl⟩)⟩,rfl⟩
  exact (card_le_card h).trans (layers_card 2 (B \ A) n)

theorem grid_incr (n t : ℕ) :
    (grid n (t+1)).card ≤ (grid n t).card + n^2*2^n := by
  have hs : seed n t ⊆ seed n (t+1) := by
    apply image_subset_image
    rw [range_subset_range,length,length]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have he : (seed n (t+1) \ seed n t).card = n*2^n := by
    rw [card_sdiff_of_subset hs,seed_card,seed_card,length,length,add_mul,one_mul,add_mul]
    omega
  have hu := layers_incr n (seed n t) (seed n (t+1))
  rw [he,←mul_assoc,←pow_two] at hu
  have hv := card_sdiff_add_card_inter (grid n (t+1)) (grid n t)
  have hw := card_le_card (inter_subset_right (s₁:=grid n (t+1)) (s₂:=grid n t))
  change (grid n (t+1) \ grid n t).card ≤ n^2*2^n at hu
  omega

theorem bracket (hn : 2 ≤ n) (hk : r*n^2*2^n ≤ k) :
    ∃ t ≥ r, k ≤ (grid n t).card ∧ (grid n t).card ≤ k + n^2*2^n := by
  have hex : ∃ t, r ≤ t ∧ k ≤ (grid n t).card := by
    refine ⟨k+r,by omega,?_⟩
    calc
      _ ≤ (k+r)*n^2 := le_trans (by omega : k ≤ k+r)
        (Nat.le_mul_of_pos_right _ (by positivity))
      _ ≤ _ := (length_lower _ _).trans (grid_lower (by omega) _)
  let t := Nat.find hex
  obtain ⟨ht,hu⟩ := Nat.find_spec hex
  refine ⟨t,ht,hu,?_⟩
  by_cases he : t=r
  · rw [he]
    exact (grid_upper n r).trans (by omega)
  change r ≤ t at ht
  have hlo : t-1 < t := by omega
  have hv : ¬ (r ≤ t-1 ∧ k ≤ (grid n (t-1)).card) := Nat.find_min hex hlo
  have hw := grid_incr n (t-1)
  rw [Nat.sub_add_cancel (show 1 ≤ t by omega)] at hw
  omega

theorem board_mono (h : A ⊆ B) (hr : r ≤ s) : board A r ⊆ board B s := by
  intro z hz
  rw [mem_board] at hz ⊢
  rcases hz with h|⟨x,hx,rfl⟩|⟨a,ha,rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨x,h hx,rfl⟩)
  exact Or.inr (Or.inr ⟨a,by omega,rfl⟩)

theorem angles_mono {P Q : Finset ℂ} (h : P ⊆ Q) : angles P ⊆ angles Q := by
  intro t ht
  obtain ⟨x,hx,y,hy,hz,rfl⟩ := mem_angles.mp ht
  exact mem_angles.mpr ⟨x,h hx,y,h hy,hz,rfl⟩

theorem trim (hn : 2 ≤ n) (hr : 3 ≤ r) (ht : r ≤ t) (hk : 2 ≤ k) (hl : k ≤ (grid n t).card) :
    ∃ A : Finset ℝ, 0∈A ∧ 1∈A ∧ A.card = k ∧
      (angles (board A r)).card ≤ (grid n t).card + 2*((grid n t).card/n) := by
  have h₀ : (0:ℝ)∈grid n t := by simpa using small_mem (r:=t) (a:=0) hn (by omega)
  have h₁ : (1:ℝ)∈grid n t := by simpa using small_mem (r:=t) (a:=1) hn (by omega)
  have hs : ({0,1} : Finset ℝ) ⊆ grid n t := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact h₀
    exact h₁
  obtain ⟨A,hA,hB,hC⟩ := exists_subsuperset_card_eq hs
    (show ({0,1} : Finset ℝ).card ≤ k by rw [card_pair zero_ne_one];exact hk) hl
  refine ⟨A,hA (by simp),hA (by simp),hC,?_⟩
  have hu := (card_le_card (board_directions hn t)).trans (directions_card (by omega) t)
  rw [card_image_of_injective _ neg_injective] at hu
  exact (card_le_card (angles_mono (board_mono hB ht))).trans hu

end Uniform

end Tower

end Boundary

end Directions.Critical
