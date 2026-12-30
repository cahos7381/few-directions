module

public import Lift30.Background.Structure.BloomLow

/-!
# An odd composite divisor distinguishes the moving two-hole families
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Moduli

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Cardinal
variable {P Q S V R A B : Finset ℂ} {F L : PlaneMap}
  {x y z p q g α β : ℂ} {i j k l h n m N r : ℕ}

/-- All nontrivial odd divisors of n−1 must be prime. -/
def Sparse (n : ℕ) := Nat.Prime (n-2) ∧
  ∀ d, 1<d → Odd d → d∣n-1 → Nat.Prime d

theorem Sparse.odd (hc : Sparse n) (hn : 5≤n) : Odd n := by
  have := Nat.odd_iff.mp (hc.1.odd_of_ne_two (by omega))
  rw [Nat.odd_iff]
  omega

theorem Sparse.single (hc : Sparse n) (hk : 1≤k)
    (hm : (2*k-1)*h+2=2*n) (ht : ∃ d, 1<d ∧ Odd d ∧ d∣h) : k=1 := by
  obtain ⟨d,hd,ho,hv⟩ := ht
  have hg : Odd ((2*k-1)*d) := (show Odd (2*k-1) from ⟨k-1,by omega⟩).mul ho
  have hl := Nat.mul_le_mul_right d (show 1≤2*k-1 by omega)
  rw [one_mul] at hl
  have hh : (2*k-1)*d ∣ 2*(n-1) := by
    rw [show 2*(n-1)=(2*k-1)*h by omega]
    exact Nat.mul_dvd_mul_left _ hv
  have hp := hc.2 _ (by omega) hg ((Nat.coprime_two_right.mpr hg).dvd_of_dvd_mul_left hh)
  rcases Nat.prime_mul_iff.mp hp with ⟨-,ha⟩|⟨-,ha⟩ <;> omega

theorem product_family (hn : 5≤n) (hi : 1 < i) (ho : Odd i)
    (hh : 1<j) (hp : Odd j) (hd : i*j∣n-1) : Family n (2*n-4) := by
  obtain ⟨l,hl⟩ := hd
  obtain ⟨k,hk⟩ := ho
  refine cut_family hn (show 2≤k+1 by omega) (even_two_mul (j*l)) ?_
    ⟨j,hh,hp,(dvd_mul_right _ _).trans (dvd_mul_left ..)⟩
  rw [show 2*(k+1)-1=i by omega,mul_left_comm,←mul_assoc i j l,←hl]
  omega

theorem flexible_four (hn : 5≤n) (hc : ¬Sparse n) : Family n (2*n-4) := by
  rcases Nat.even_or_odd n with he|ho
  · exact paired hn he
  by_cases hp : Nat.Prime (n-2)
  · have hx : ¬∀ d, 1<d → Odd d → d∣n-1 → Nat.Prime d := fun h => hc ⟨hp,h⟩
    push Not at hx
    obtain ⟨d,hd,ho',hv,ht⟩ := hx
    obtain ⟨i,hi,hi',hid⟩ := (Nat.not_prime_iff_exists_dvd_ne hd).mp ht
    obtain ⟨j,hj⟩ := hi
    have h₀ : 1 < i := by
      by_contra! he
      rw [show i=0 by omega,zero_mul] at hj
      omega
    have h₁ : 1<j := by
      by_contra! he
      interval_cases j <;> simp_all
    rw [hj] at ho' hv
    exact product_family hn h₀ (ho'.of_dvd_nat (dvd_mul_right ..))
      h₁ (ho'.of_dvd_nat (dvd_mul_left ..)) hv
  have ho' : Odd (n-2) := by
    rw [Nat.odd_iff] at ho ⊢
    omega
  exact full_family hn (full_exists hn ho' hp)

end Turn.Moduli

end Directions
