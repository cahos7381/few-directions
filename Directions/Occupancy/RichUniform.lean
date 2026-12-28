module

public import Directions.Occupancy.RichFraction
public import Directions.Occupancy.ViewBudget

/-!
# A uniform power condition for the density parameter
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}


variable {D : Finset ℝ} {P S O X Y Z : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}
    {a : Scene S P D} {b : Table I R n q}
    {C o V p' r s w m c d J K M N W j' s' v x y t g α β γ μ : ℕ}

namespace Rich


def Uniform (C n : ℕ) : Prop :=
  60000000000000*C ≤ n ∧ budget 3 ≤ n ∧ ∃ s α β c,
    Input s α β c ∧ s+β ≤ 2*s+2*α ∧
    ((3*(divisor 1*c))*(2*C))^(2*s+2*α) ≤ n^(2*s+2*α-(s+β))

theorem Uniform.mono (h : Uniform C n) (hh : n ≤ m) : Uniform C m := by
  obtain ⟨hc,hg,s,α,β,c,a,he,hb⟩ := h
  exact ⟨hc.trans hh,hg.trans hh,s,α,β,c,a,he,hb.trans (Nat.pow_le_pow_left hh _)⟩

theorem Uniform.majority (h : Uniform C P.card) (hm : (lines P).card ≤ 2*P.card)
    (hs : S ⊆ P) (hv : ∀ x ∈ S, Vertex S x) (ha : P.card ≤ C*S.card+1) :
    budget 3 ≤ P.card ∧ ∃ A ⊆ P, OnConic A ∧ 2*P.card ≤ 3*A.card := by
  obtain ⟨_,hg,s,α,β,c,g',he,hb⟩ := h
  have hh : 2 ≤ budget 3 := by decide
  have hc : 0 < C := by by_contra! e;rw [show C=0 by omega,zero_mul] at ha;omega
  have hs' : P.card ≤ 2*C*S.card := by rw [mul_assoc];omega
  refine ⟨hg,g'.majority_subset (by decide : 0<1) (by omega) (by simpa using hm) hs hv ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < 2*C) (2*s+2*α))
  calc
    _ = ((3*(divisor 1*c))*(2*C))^(2*s+2*α) * P.card^(s+β) := by
      rw [mul_pow _ (2*C),mul_comm _ ((2*C)^_),mul_assoc]
    _ ≤ P.card^(2*s+2*α-(s+β))*P.card^(s+β) := Nat.mul_le_mul_right _ hb
    _ = P.card^(2*s+2*α) := by rw [←pow_add,Nat.sub_add_cancel he]
    _ ≤ (2*C*S.card)^(2*s+2*α) := Nat.pow_le_pow_left hs' _
    _ = _ := mul_pow .. 

def ample (s α β c n v : ℕ) :=
  (12*(divisor 1*c))^(2*s+2*α)*n^(s+β) ≤ v^(2*s+2*α)

theorem ample.wide_one (h : ample s α β c n v) : wide s α β c 1 n v :=
  (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
      (Nat.mul_le_mul_right _ (by decide : 3 ≤ 12)) _)).trans h


theorem Input.uniform (g' : Input s α β c) (he : s+β ≤ 2*s+2*α)
    (hv : v ≤ n) (hn : 0<n) (h : ample s α β c n v) :
    ∃ C : ℕ, 0<C ∧ Uniform C n ∧ n ≤ C*v := by
  have hd := g'.length (by decide : 0<1) hn h.wide_one
  have hv' : 0 < v := by omega
  let C := n/v+1
  have hc : 0<C := Nat.succ_pos _
  have hC : C*v ≤ 2*n := by
    unfold C
    rw [add_mul,one_mul]
    have := Nat.div_mul_le_self n v
    omega
  refine ⟨C,hc,?_,((Nat.div_lt_iff_lt_mul hv').mp (Nat.lt_succ_self _)).le⟩
  have hm : 10^28 ≤ v := (g'.enough (by decide : 0<1) hn hv (by omega) h.wide_one).big
  have hl : 60000000000000*C ≤ n := by
    have hz := Nat.mul_le_mul_left C hd
    omega
  refine ⟨hl,(show budget 3 ≤ 10^28 by decide).trans (hm.trans hv),s,α,β,c,g',he,?_⟩
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hv' (2*s+2*α))
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hn (s+β))
  calc
    _ = (3*(divisor 1*c)*(2*C)*v)^(2*s+2*α)*n^(s+β) := by rw [←mul_pow]
    _ ≤ (12*(divisor 1*c)*n)^(2*s+2*α)*n^(s+β) := by
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_left
      linarith only [Nat.mul_le_mul_left (divisor 1*c) hC]
    _ = n^(2*s+2*α)*((12*(divisor 1*c))^(2*s+2*α)*n^(s+β)) := by
      rw [mul_pow _ n,mul_comm _ (n^(2*s+2*α)),mul_assoc]
    _ ≤ n^(2*s+2*α)*v^(2*s+2*α) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [mul_right_comm _ (v^_),←pow_add,Nat.sub_add_cancel he]

end Rich

end Views

end Directions
