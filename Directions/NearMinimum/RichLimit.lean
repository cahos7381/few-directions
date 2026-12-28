module

public import Directions.NearMinimum.RichProfile

/-!
# Passing from discrete exponents to any rational above 31/46
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

namespace Rich
variable {a d n v b C L : ℕ}

/-- The only external premise in the asymptotic applications. -/
def FiveParameter : Prop := ∀ K : ℕ, 0<K → ∃ B : ℕ, 0<B ∧ SZ K B

theorem gap (ha : 31*d < 46*a) (hl : 2*a < L) :
    (31*L)*d+1 ≤ a*(46*L-2) := by
  rw [Nat.mul_sub]
  have hh := Nat.mul_le_mul_right L (Nat.succ_le_of_lt ha)
  have hp : a*2 + (31*L)*d + 1 ≤ a*(46*L) := by linarith only [hh,hl]
  omega

theorem absorb (hd : 0<d) (he : (31*L)*d+1 ≤ a*(46*L-2))
    (hn : 0<n) (ht : ((10^18*b*C^3)^(46*L-2))^d ≤ n) (hv : n^a ≤ v^d) :
    size L b C n v := by
  apply Tenth.monotone_pow hd.ne'
  rw [mul_pow]
  calc
    _ ≤ n*(n^(31*L))^d := Nat.mul_le_mul_right _ ht
    _ = n^((31*L)*d+1) := by rw [pow_succ,←pow_mul,mul_comm]
    _ ≤ n^(a*(46*L-2)) := Nat.pow_le_pow_right hn he
    _ = (n^a)^(46*L-2) := pow_mul .. 
    _ ≤ (v^d)^(46*L-2) := Nat.pow_le_pow_left hv _
    _ = _ := pow_right_comm ..

theorem FiveParameter.eventually (h : FiveParameter) (C : ℕ) (hd : 0<d) (ha : 31*d < 46*a) :
    ∃ L b N : ℕ, 0<L ∧ 0<b ∧ SZ L b ∧ 0<N ∧
      ∀ n v : ℕ, N ≤ n → n^a ≤ v^d → size L b C n v := by
  let L := 2*a+1
  obtain ⟨b,hb,hb'⟩ := h L (Nat.succ_pos _)
  refine ⟨L,b,((10^18*b*C^3)^(46*L-2))^d+1,Nat.succ_pos _,hb,hb',Nat.succ_pos _,?_⟩
  exact fun n v hn hv => absorb hd (gap ha (Nat.lt_succ_self _)) (by omega) (by omega) hv
end Rich

end Views

end Directions
