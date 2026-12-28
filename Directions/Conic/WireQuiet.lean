module

public import Directions.Conic.WireLoad

/-!
# Bounding defects on translations of an arbitrary set of starting times
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

def Quiet (P : Finset ℂ) (I : Finset ℕ) (N H : ℕ) :=
  ∀ i<N, ∑ s∈I,(holes P (s+i)).card ≤ H

def margin (r b : ℕ) := r+2*b+500

theorem batch {f : ℕ → ℕ → ℕ}
    (h : ∀ j<n,∑ s∈I,f s j≤H) : (∑ s∈I,∑ j∈range n,f s j)≤n*H := by
  rw [sum_comm]
  simpa only [sum_const,card_range,smul_eq_mul] using
    sum_le_sum (s:=range n) fun j hj => h j (mem_range.mp hj)

theorem Quiet.fails (hq : Quiet P I N H) (hP : Regular P) (hi : i+9≤N) :
    (∑ s∈I,(fail P (s+i)).card) ≤ 99*H := by
  have h := batch (I:=I) (n:=9) (H:=H) (f:=fun s j => (holes P (s+i+j)).card)
    (fun j hj => by simp only [Nat.add_assoc];exact hq _ (by omega))
  have hl := sum_le_sum (s:=I) fun s _ => fail_le hP (s+i)
  rw [←mul_sum] at hl
  have hu := sum_le_sum (s:=I) fun s _ => cold_le P (s+i)
  linarith only [h,hl,hu]

theorem Quiet.damage (hq : Quiet P I N H) (hP : Regular P) (hi : i+n+9≤N) :
    (∑ s∈I,(damaged P n (s+i)).card) ≤ n*(99*H) := by
  apply (sum_le_sum (s:=I) fun s _ => damage_le P n (s+i)).trans
  apply batch
  intro j hj
  simp only [Nat.add_assoc]
  exact hq.fails hP (by omega)

theorem Quiet.loses (hq : Quiet P I N H) (hP : Regular P) (hi : i+2*n+27≤N) :
    (∑ s∈I,(lost P n (s+i)).card) ≤ (n+2)*((n+18)*(99*H)) := by
  apply (sum_le_sum (s:=I) fun s _ => lost_le hP n (s+i)).trans
  rw [sum_add_distrib,show n+2=1+(n+1) by omega,add_mul,one_mul]
  refine Nat.add_le_add (hq.damage hP (by omega)) ?_
  apply batch
  intro j hj
  simp only [Nat.add_assoc]
  exact hq.damage hP (by omega)

end Local

variable {R T L H W D B₁ : ℕ} {I : Finset ℕ} {a₀ a₁ : ℕ × ℂ}
namespace Local

theorem Quiet.broken_le (hq : Quiet P I (margin r b₀) H) (hP : Regular P) :
    broken P I r b₀ ≤ (r+b₀+100)*(99*H) := by
  simpa only [broken,Nat.add_zero,stretch] using
    hq.damage (i:=0) (n:=stretch r b₀) hP (by unfold margin stretch;omega)

theorem Quiet.missed_le (hq : Quiet P I (margin r b₀) H) (hP : Regular P) :
    missed P I r b₀ ≤ r*((b₀+195)*((b₀+211)*(99*H))) := by
  unfold missed
  apply batch
  intro j hj
  exact hq.loses (n:=b₀+193) hP (by unfold margin;omega)

theorem Quiet.pairs (hq : Quiet P I (margin r b₀) H) (hP : Regular P) (hr : 2*R≤r)
    (hp : 0<r) :
    b₀*(I.card*P.card) ≤ b₀*litSquare P R + 11560*(I.card*P.card) +
      b₀*(198*(r+b₀+100)+396*(b₀+195)*(b₀+211))*H := by
  apply Nat.le_of_mul_le_mul_left _ hp
  have h₁ := Nat.mul_le_mul_left (r*b₀) (hq.broken_le hP)
  have h₂ := Nat.mul_le_mul_left b₀ (hq.missed_le hP)
  linarith only [h₁,h₂,raw hP hr I b₀]

end Local

end Wiring

end Directions
