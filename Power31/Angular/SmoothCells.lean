/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Angular.SmoothChord

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Polar

open Real

/-!
# Rank arithmetic for the ancestor, middle cell and fine witness
-/

variable {a b n m i j t c u v w k l z y C A B N M : ℕ} {f : ℕ → ℝ}
  {p q d e g α β ρ H δ D : ℝ} {R : ℝ → ℝ} {T : Table} {P : Finset ℂ}


namespace Smooth

def L : ℕ := 2^32
def K : ℕ := 2^20
def radius : ℝ := 1/(10*(L:ℝ)*K)

theorem L_pos : 0 < L := by unfold L;positivity
theorem K_pos : 0 < K := by unfold K;positivity
theorem radius_pos : 0 < radius := by unfold radius L K;positivity
theorem radius_small : radius ≤ 1/100 := by norm_num [radius,L,K]

structure Middle (a n b m w : ℕ) : Prop where
  pos : 0 < w
  large : n = 9*(L*(K*w))
  medium : m = 9*(K*w)
  first : 5*a + 2*n ≤ 5*b
  last : 5*(b+m) ≤ 5*a + 3*n

theorem middle (hw : 0 < w) (hi : 4 ≤ i) (hj : j ∈ bar (i*L) L) :
    Middle ((i-4)*(L*(K*w))) (9*(L*(K*w))) ((j-4)*(K*w)) (9*(K*w)) w := by
  have h₀ : 4 ≤ j := by
    have hL := Nat.le_mul_of_pos_right i L_pos
    exact hi.trans (hL.trans (mem_bar.mp hj).1)
  obtain ⟨h₁,h₂⟩ := mem_bar.mp hj
  have hb : (i-4)*L+4*L=i*L := by rw [←add_mul,Nat.sub_add_cancel hi]
  have hleft : 5*((i-4)*L)+2*(9*L) ≤ 5*(j-4) := by
    norm_num [L] at *
    omega
  have hright : 5*((j-4)+9) ≤ 5*((i-4)*L)+3*(9*L) := by
    norm_num [L] at *
    omega
  refine ⟨hw,rfl,rfl,?_,?_⟩
  · simpa only [add_mul,mul_assoc] using Nat.mul_le_mul_right (K*w) hleft
  simpa only [mul_add,add_mul,mul_assoc] using Nat.mul_le_mul_right (K*w) hright

theorem Middle.parent_pos (h : Middle a n b m w) : 0 < n :=
  h.large ▸ Nat.mul_pos (by decide) (Nat.mul_pos L_pos (Nat.mul_pos K_pos h.pos))

theorem Middle.mid_pos (h : Middle a n b m w) : 0 < m :=
  h.medium ▸ Nat.mul_pos (by decide) (Nat.mul_pos K_pos h.pos)

theorem Middle.inside (h : Middle a n b m w) : Inside a n b m :=
  ⟨by have := h.first;omega,by have := h.last;omega⟩

theorem Middle.ratio (h : Middle a n b m w) : n = L*m := by
  rw [h.large,h.medium]
  ring

theorem closed_cell (hw : 0 < w) (hl : 0 < l) (ht : b*w ≤ t) (ht' : t ≤ (b+l)*w) :
    ∃ z ∈ bar b l, z*w ≤ t ∧ t ≤ z*w+w := by
  rcases ht'.eq_or_lt with he|he
  · have hs : (b+l-1)*w+w=(b+l)*w := by
      rw [←Nat.succ_mul,show (b+l-1).succ=b+l by omega]
    exact ⟨b+l-1,mem_bar.mpr (by omega),by omega,by omega⟩
  have hb := cell_bounds t hw
  have h₁ := (Nat.le_div_iff_mul_le hw).mpr ht
  have h₂ := Nat.lt_of_mul_lt_mul_right (hb.1.trans_lt he)
  exact ⟨t/w,mem_bar.mpr ⟨h₁,h₂⟩,hb.1,by rw [add_mul,one_mul] at hb;omega⟩

theorem Middle.child (h : Middle a n ((j-4)*(K*w)) m w)
    (ht : (j-4)*(K*w) ≤ t) (ht' : t ≤ (j-4)*(K*w)+m) :
    ∃ z ∈ bar ((j-4)*K) (9*K), let c := (z-4)*w
      Inside a n c (9*w) ∧ c+4*w ≤ t ∧ t+4*w ≤ c+9*w := by
  have h₁ : (j-4)*K*w ≤ t := by rwa [mul_assoc]
  have h₂ : t ≤ ((j-4)*K+9*K)*w := by
    rw [add_mul,mul_assoc,mul_assoc 9,←h.medium]
    exact ht'
  obtain ⟨z,hz,hz₁,hz₂⟩ := closed_cell h.pos (Nat.mul_pos (by decide) K_pos) h₁ h₂
  have hl := h.first
  have hr := h.last
  have hn : 100*w ≤ n := by
    rw [h.large]
    norm_num [L,K]
    omega
  have hz₃ : 4 ≤ z := Nat.le_of_mul_le_mul_right (by omega : 4*w ≤ z*w) h.pos
  have hc : (z-4)*w+4*w=z*w := by rw [←add_mul,Nat.sub_add_cancel hz₃]
  exact ⟨z,hz,⟨by omega,by omega⟩,by omega,by omega⟩

end Smooth

end Directions.BandGap.Lift.Polar
