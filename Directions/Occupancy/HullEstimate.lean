module

public import Directions.Occupancy.HullConcentrate

/-!
# Polynomial bounds for the two counting inequalities
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Corners

theorem sum_squares (L : ℕ) : 6 * (∑ i ∈ range L, (L-i)^2) = L*(L+1)*(2*L+1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_range_succ',Nat.sub_zero, mul_add]
    simp only [Nat.succ_sub_succ_eq_sub]
    rw [ih]
    ring

theorem norm2_formula (L : ℕ) : 12*norm2 L = L*(L+1)^2*(L+2) := by
  induction L with
  | zero => simp [norm2]
  | succ L ih =>
    have he : norm2 (L+1) = norm2 L + ∑ i ∈ range (L+1), (L+1-i)^2 := by
      unfold norm2
      rw [sum_range_succ']
      simp only [zero_add]
      congr 1
      apply sum_congr rfl
      intro i hi
      rw [sum_range_succ,show L+1-(i+1+L) = 0 by omega,zero_pow (by decide : 2 ≠ 0),add_zero]
      apply sum_congr rfl
      intro j hj
      rw [show L+1-(i+1+j) = L-(i+j) by omega]
    rw [he,mul_add,ih,show 12 * (∑ i ∈ range (L+1), (L+1-i)^2) =
      2*((L+1)*(L+1+1)*(2*(L+1)+1)) by rw [←sum_squares (L+1)];ring]
    ring

/-- Scale by D to make a finite interval certificate use only natural numbers. -/
theorem estimate {n D m W o b t r u v M T R : ℕ}
    (hn : 0 < n) (ho : u*n ≤ D*o) (hb : v*n ≤ D*b)
    (hm : D*m ≤ M*n) (ht : D*t ≤ T*n) (hr : D*r ≤ R*n)
    (he : (o*b)^2 ≤ m*W*(t*r)) :
    (u*v)^2*n ≤ D*M*W*T*R := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < n^3 from by positivity)
  calc
    _ = (u*n*(v*n))^2 := by ring
    _ ≤ (D*o*(D*b))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul ho hb) _
    _ = D^4*(o*b)^2 := by ring
    _ ≤ D^4*(m*W*(t*r)) := Nat.mul_le_mul_left _ he
    _ = D*(D*m)*W*(D*t*(D*r)) := by ring
    _ ≤ D*(M*n)*W*(T*n*(R*n)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)) (Nat.mul_le_mul ht hr)
    _ = _ := by ring


variable {n m a N D L u v E F M B J K : ℕ}

def Second (n m a : ℕ) : Prop := ∀ L : ℕ,
    ((a-1)*((n-2-a-2)*L+2*(n-2)-(3*L+2*(m+3))))^2 ≤
      m*norm2 L * ((n-2-a)*(2*a+(n-2-a)*4))

theorem interval (hn : N ≤ n) (hp : 2 ≤ N) (ha : a ≤ n-2)
    (hm : D*m ≤ M*n) (hb : D*(2*m) ≤ 2*D*n + B*n + D*6)
    (he : Second n m a) (hl : J*n ≤ D*(n-2-a)) (hk : D*(n-2-a) ≤ K*n)
    (hu : u+K+E ≤ D) (hu' : 3*D ≤ E*N) (hv : v+B+F ≤ J*L)
    (hv' : D*(5*L+16) ≤ F*N)
    (hc : D*M*(L*(L+1)^2*(L+2))*K*(2*D+2*K) < 12*(u*v)^2*N) : False := by
  have h₁ : u*n ≤ D*(a-1) := by
    have hs := Nat.mul_le_mul_right n hu
    have ht := hu'.trans (Nat.mul_le_mul_left E hn)
    rw [add_mul,add_mul] at hs
    have hf : D*n = D*(n-2-a)+D*a+2*D := by
      have : n = n-2-a+a+2 := by omega
      calc
        _ = D*(n-2-a+a+2) := congrArg (D*·) this
        _ = _ := by ring
    rw [hf] at hs
    rw [Nat.mul_sub,mul_one]
    omega
  have h₂ : v*n ≤ D*((n-2-a-2)*L+2*(n-2)-(3*L+2*(m+3))) := by
    have hs := Nat.mul_le_mul_right n hv
    have ht := hv'.trans (Nat.mul_le_mul_left F hn)
    have hz := Nat.mul_le_mul_right L hl
    rw [add_mul,add_mul] at hs
    rw [mul_right_comm J n L] at hz
    rw [Nat.mul_sub,mul_add,mul_add,←mul_assoc D, Nat.mul_sub, Nat.sub_mul]
    rw [show D*(2*(n-2)) = 2*(D*n-2*D) by rw [mul_left_comm,Nat.mul_sub,mul_comm D 2],
        show D*(3*L) = 3*(D*L) by ring,show D*(2*(m+3)) = D*(2*m)+6*D by ring]
    rw [show D*(5*L+16) = 5*(D*L)+16*D by ring] at ht
    rw [show 2*D*n = 2*(D*n) by ring,mul_comm D 6] at hb
    rw [mul_assoc D 2 L,mul_left_comm D 2 L]
    omega
  have h₃ : D*(2*a+(n-2-a)*4) ≤ (2*D+2*K)*n := by
    have ht := Nat.mul_le_mul_left D (show a+(n-2-a) ≤ n by omega)
    rw [mul_add] at ht
    rw [mul_add,mul_left_comm D 2 a,←mul_assoc D _ 4,mul_comm _ 4,add_mul,mul_assoc,mul_assoc]
    omega
  have hh := estimate (show 0 < n by omega) h₁ h₂ hm hk h₃ (he L)
  apply (not_le.mpr hc)
  calc
    _ ≤ 12*(u*v)^2*n := Nat.mul_le_mul_left _ hn
    _ = 12*((u*v)^2*n) := by ring
    _ ≤ 12*(D*M*norm2 L*K*(2*D+2*K)) := Nat.mul_le_mul_left _ hh
    _ = D*M*(12*norm2 L)*K*(2*D+2*K) := by ring
    _ = _ := by rw [norm2_formula]

end Corners

end Directions
