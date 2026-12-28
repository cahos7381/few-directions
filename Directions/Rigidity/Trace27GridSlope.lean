module

public import Directions.Rigidity.Trace27GridDeficit

/-!
# Controlling the boundary by a nearest-neighbor Lipschitz bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wolff.Lattice

open scoped Classical
variable {n i j : ℕ} {t B R h M : ℝ} {u : ℕ → ℕ → ℝ}
variable {X Y : Mesh}


variable {D : ℝ}

structure Slope (n : ℕ) (u : Mesh) (D : ℝ) : Prop where
  nonneg : 0 ≤ D
  horizontal : ∀ i j, i < n → j ≤ n → |u (i+1) j-u i j| ≤ D
  vertical : ∀ i j, i ≤ n → j < n → |u i (j+1)-u i j| ≤ D

theorem along (f : ℕ → ℝ) (i : ℕ) (hf : ∀ k, k < i → |f (k+1)-f k| ≤ D) :
    |f i - f 0| ≤ i*D := by
  rw [← sum_range_sub f i]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s:=range i) (fun k hk => hf k (mem_range.mp hk))

theorem Slope.spread (s : Slope n u D) (hi : i ≤ n) (hj : j ≤ n) :
    |u i j-u 0 0| ≤ 2*n*D := by
  have h₁ := along (fun a => u a j) i (fun a ha => s.horizontal a _ (ha.trans_le hi) hj)
  have h₂ := along (u 0) j (fun b hb => s.vertical _ b (Nat.zero_le _) (hb.trans_le hj))
  have hx : (i:ℝ) ≤ n := by exact_mod_cast hi
  have hy : (j:ℝ) ≤ n := by exact_mod_cast hj
  apply (abs_sub_le _ (u 0 j) _).trans
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hx s.nonneg,mul_le_mul_of_nonneg_right hy s.nonneg]

def ceiling (n : ℕ) (u : Mesh) (D : ℝ) := u 0 0 + 2*n*D

theorem Slope.level_le (s : Slope n u D) (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    u i j ≤ ceiling n u D := by
  unfold ceiling
  linarith only [(abs_le.mp (s.spread hi hj)).2]

theorem Slope.deficit_le (s : Slope n u D) (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) :
    deficit (ceiling n u D) (level u) i j ≤ 4*n*D := by
  simp only [deficit,ceiling,level]
  linarith only [(abs_le.mp (s.spread hi hj)).1]

theorem cut_increment {x y : ℝ} (hD : 0 ≤ D) (h : |y-x| ≤ D) (B : ℝ) :
    (B-x) - (B-max x y) ≤ D := by
  have hm : max x y ≤ D+x := max_le (by linarith) (by linarith [(abs_le.mp h).2])
  linarith

theorem edge_sum {f g : ℕ → ℝ}
    (hn : f n ≤ 8*n*D) (hs : ∀ k, k < n → f k - g k ≤ 2*D) :
    (∑ k ∈ range (n+1), f k) - (∑ k ∈ range n, g k) ≤ 10*n*D := by
  have hx := sum_le_sum (s := range n) (fun k hk => hs k (mem_range.mp hk))
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hx
  rw [sum_range_succ]
  linarith only [hn,hx]

theorem Slope.wall_y (s : Slope n u D) :
    wallY n (n+1) (deficit (ceiling n u D) (level u)) -
      wallY n n (deficit (ceiling n u D) (hor u)) ≤ 10*n*D := by
  apply edge_sum
  · linarith only [s.deficit_le n 0 le_rfl (Nat.zero_le _),s.deficit_le n n le_rfl le_rfl]
  intro k hk
  simp only [deficit,hor,level]
  linarith only [cut_increment s.nonneg (s.horizontal k 0 hk (Nat.zero_le _)) (ceiling n u D),
    cut_increment s.nonneg (s.horizontal k n hk le_rfl) (ceiling n u D)]

theorem Slope.wall_x (s : Slope n u D) :
    wallX n (n+1) (deficit (ceiling n u D) (level u)) -
      wallX n n (deficit (ceiling n u D) (ver u)) ≤ 10*n*D := by
  apply edge_sum
  · linarith only [s.deficit_le 0 n (Nat.zero_le _) le_rfl,s.deficit_le n n le_rfl le_rfl]
  intro k hk
  simp only [deficit,ver,level]
  linarith only [cut_increment s.nonneg (s.vertical 0 k (Nat.zero_le _) hk) (ceiling n u D),
    cut_increment s.nonneg (s.vertical n k le_rfl hk) (ceiling n u D)]

theorem grid_bound (rise : rising n u) (s : Slope n u D) :
    box n n (drift u) ≤ 40*n*D := by
  apply (drift_walls rise s.level_le).trans
  linarith only [s.wall_x,s.wall_y]

end Wolff.Lattice

end Directions
