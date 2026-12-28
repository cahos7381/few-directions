module

public import Directions.NearMinimum.RichPaper
public import Directions.Occupancy.LookThreshold

/-!
# The family of exponents approaching 31/46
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


/-- The five-parameter point-curve estimate at epsilon 1/(21L).
All conditional statements carry this premise explicitly. -/
def SZ (L b : ℕ) : Prop := Incidence (21*L) (2*L-1) (10*L) b

/-- Integer version of the size condition used for all consequences below.
The letter C bounds the number of directions by 2 C n. -/
def size (L b C n v : ℕ) : Prop :=
  (10^18*b*C^3)^(46*L-2)*n^(31*L) ≤ v^(46*L-2)

namespace SZ

variable {b : ℕ} (h : SZ L b) (hl : 0<L) (hb : 0<b)
include h hl hb

theorem input : Input (21*L) (2*L-1) (10*L) (100*b) :=
  ⟨by omega,by omega,by omega,by omega,Incidence.estimate h (by omega) hb⟩

omit h hb in
theorem wide (ha : size L b C n v) :
    Rich.wide (21*L) (2*L-1) (10*L) (100*b) C n v := by
  unfold Rich.wide
  rw [show 2*(21*L)+2*(2*L-1)=46*L-2 by omega,show 21*L+10*L=31*L by omega]
  have hh : 3*(divisor C*(100*b)) ≤ 10^18*b*C^3 := by
    unfold divisor
    linarith only [Nat.zero_le (b*C^3)]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)).trans ha

omit h hb in
theorem ample (ha : size L b 1 n v) :
    Rich.ample (21*L) (2*L-1) (10*L) (100*b) n v := by
  unfold Rich.ample
  rw [show 2*(21*L)+2*(2*L-1)=46*L-2 by omega,show 21*L+10*L=31*L by omega]
  have hh : 12*(divisor 1*(100*b)) ≤ 10^18*b*1^3 := by
    unfold divisor
    linarith only [Nat.zero_le b]
  exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hh _)).trans ha

theorem threshold (hv : v ≤ n) (hn : 0<n) (ha : size L b 1 n v) :
    ∃ C : ℕ, 0<C ∧ sevenThreshold C ≤ n ∧ n ≤ C*v :=
  threshold_uniform (h.input hl hb) (by omega) hv hn (ample hl ha)

end SZ


theorem size_twentyseven {b : ℕ} :
    size 27 b C n v ↔ (10^18*b*C^3)^40*n^27 ≤ v^40 := by
  unfold size
  rw [show 46*27-2=40*31 by decide,show 31*27=27*31 by decide,
    pow_mul, pow_mul n, pow_mul v,←mul_pow]
  exact ⟨Tenth.monotone_pow (by decide : 31 ≠ 0),fun h => Nat.pow_le_pow_left h _⟩

theorem profiles (hl : 0<L) :
    31*(46*L-2) < 46*(31*L) ∧
    (31*L)*(46*(L+1)-2) = (31*(L+1))*(46*L-2)+62 := by
  constructor
  · omega
  rw [Nat.mul_sub,Nat.mul_sub]
  have h := Nat.mul_le_mul_left (31*L) (show 2 ≤ 46*(L+1) by omega)
  have h' := Nat.mul_le_mul_left (31*(L+1)) (show 2 ≤ 46*L by omega)
  have hx : 31*L*(46*(L+1))+31*(L+1)*2=31*(L+1)*(46*L)+31*L*2+62 := by ring
  omega

end Rich

end Views

end Directions
