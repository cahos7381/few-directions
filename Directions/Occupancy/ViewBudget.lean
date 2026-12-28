module

public import Directions.Occupancy.ViewMajority

/-!
# Fourth-power incidence estimates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

variable {r m n C o b J L w T : ℕ}

def budget (C : ℕ) := 60000000000000*C^4

theorem large (hc : 0 < C) (hn : budget C ≤ n) : 60000000000000 ≤ n := by
  have := Nat.one_le_pow 4 C hc
  unfold budget at hn
  omega

theorem reach (hc : 0 < C) (hn : budget C ≤ n) (hv : n ≤ C*(r+4))
    (hm : m ≤ 2*n) :
    20*(1000000*C^2) ≤ r ∧ 36+16*(m/(34*C)) ≤ r := by
  have h₂ := Nat.one_le_pow 2 C hc
  have h₃ := Nat.pow_le_pow_right hc (show 3 ≤ 4 by decide)
  have h : 60000000000000*C^2 ≤ r+4 := by
    apply Nat.le_of_mul_le_mul_left _ hc
    refine le_trans ?_ (hn.trans hv)
    unfold budget
    calc
      _ = 60000000000000*C^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h₃
  have hr : 20*(1000000*C^2) ≤ r := by omega
  refine ⟨hr,?_⟩
  have hd := Nat.div_mul_le_self m (34*C)
  have hv' : 34*(m/(34*C)) ≤ 2*(r+4) := by
    apply Nat.le_of_mul_le_mul_right _ hc
    calc
      _ = m/(34*C)*(34*C) := by ring
      _ ≤ 2*n := hd.trans hm
      _ ≤ 2*(C*(r+4)) := Nat.mul_le_mul_left _ hv
      _ = _ := by ring
  omega

theorem levels (hc : 0 < C) (hn : budget C ≤ n) (ho : n ≤ 13*o)
    (hJ : J = 1000000*C^2) (hb : b = o/J+1) :
    o ≤ (J+1)*b ∧ 10*J*(b+4*J) ≤ 19*o := by
  have hj : 0 < J := by rw [hJ]; positivity
  have h₁ : o < b*J := (Nat.div_lt_iff_lt_mul hj).mp (by omega)
  have h₂ : b*J ≤ o+J := by
    rw [hb,add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self o J) _
  have h₃ : 10*J+40*J^2 ≤ 9*o := by
    have h₄ := Nat.pow_le_pow_right hc (by decide : 2 ≤ 4)
    rw [hJ,mul_pow,←pow_mul,show (2:ℕ)*2 = 4 from rfl]
    unfold budget at hn
    omega
  constructor
  · rw [mul_comm, mul_add];omega
  rw [show 10*J*(b+4*J) = 10*(b*J) + 40*J^2 by ring]
  omega

theorem retained (hr : 36+16*(m/L) ≤ r) (ht : (r-4)*o ≤ 2*T)
    (hl : T ≤ w + o * (7+m/L*4)) : r*o ≤ 4*w := by
  have h1 := Nat.mul_le_mul_right o hr
  rw [add_mul,mul_assoc] at h1
  rw [Nat.sub_mul] at ht
  rw [mul_add,mul_comm o 7,mul_comm o (_*4),mul_right_comm] at hl
  omega

theorem sparse_upper (hr : 20*J ≤ r) (hb : 10*J*(b+4*J) ≤ 19*o) :
    J*(2*o+r*(b+4*J)) ≤ 2*o*r := by
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 10)
  calc
    _ = 20*J*o + (10*J*(b+4*J))*r := by ring
    _ ≤ r*o+19*o*r := Nat.add_le_add (Nat.mul_le_mul_right _ hr) (Nat.mul_le_mul_right _ hb)
    _ = 10*(2*o*r) := by ring

theorem conflict (hc : 0 < C) (hn : budget C ≤ n)
    (ho : n ≤ 13*o) (hm : m ≤ 2*n) (hv : n ≤ C*(r+4))
    (hJ : J = 1000000*C^2) (hb : b = o/J+1) (hL : L = 34*C)
    (ht : (r-4)*o ≤ 2*T) (hl : T ≤ w + o * (7+m/L*4))
    (hu : w^2 ≤ m * (L*L) * (r*(2*o + r*(b+4*J)))) : False := by
  obtain ⟨hr,hd⟩ := reach hc hn hv hm
  rw [←hL] at hd
  rw [←hJ] at hr
  have hu' := sparse_upper hr (levels hc hn ho hJ hb).2
  have hl' := Nat.pow_le_pow_left (retained hd ht hl) 2
  have h1 : 0 < J := by rw [hJ]; positivity
  have h2 : 0 < r := by omega
  have h3 : 0 < o := by have := large hc hn; omega
  have h4 : J*o ≤ 32*m*(L*L) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < r*r*o)
    calc
      _ = J*(r*o)^2 := by ring
      _ ≤ J*(4*w)^2 := Nat.mul_le_mul_left _ hl'
      _ = J*16*w^2 := by ring
      _ ≤ J*16*(m*(L*L)*(r*(2*o+r*(b+4*J)))) := Nat.mul_le_mul_left _ hu
      _ = 16*m*(L*L)*r * (J*(2*o+r*(b+4*J))) := by ring
      _ ≤ 16*m*(L*L)*r * (2*o*r) := Nat.mul_le_mul_left _ hu'
      _ = 32*m*(L*L)*(r*r*o) := by ring
  have h5 := Nat.mul_le_mul_right (C^2) (show m ≤ 26*o by omega)
  rw [hL,hJ,show 32*m*(34*C*(34*C)) = 36992*(m*C^2) by ring,
    mul_right_comm 1000000] at h4
  have : 0 < o*C^2 := by positivity
  rw [mul_assoc 1000000] at h4
  rw [mul_assoc 26] at h5
  omega

end Views

end Directions
