/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Background.Orders.Corona28Fold
public import Lift30.Background.Orders.Corona28Period
public import Lift30.Background.Results.JamisonLayerBudget
public import Lift30.Thresholds.FixedCap
public import Directions.Arithmetic.Arithmetic28Uniform

/-!
# Elementary bounds on the degree cap and its prime neighbours
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Arithmetic.Stair Phase Corona Literal

variable {n m t d s r q : ℕ} {P : Finset ℂ} {K : IntermediateField ℚ ℝ}

theorem even_eligible (he : Even t) (ht : 4≤t) (hd : t≤4*d) : Eligible d t := by
  have h := totient_ratio_mono (even_iff_two_dvd.mp he) (by omega)
  rw [Nat.totient_two] at h
  exact ⟨ht,by omega⟩

theorem cap_lower (hd : 0<d) : 4*d≤cap d :=
  (even_eligible (even_iff_two_dvd.mpr (by omega)) (by omega) le_rfl).le_cap

theorem cap_strict (hd : 0<d) : 2*d+2<cap d := by
  have := cap_lower hd
  have := six_le_cap hd
  omega

theorem totient_scale (ho : Odd n) (hd : t∣n) (ht : 4*t≤t.totient^2) :
    4*n≤n.totient^2 := by
  obtain ⟨k,rfl⟩ := hd
  have hk := (totient_sq k).2 (Nat.odd_mul.mp ho).2
  rw [←mul_assoc]
  refine (Nat.mul_le_mul ht hk).trans ?_
  rw [←mul_pow]
  exact Nat.pow_le_pow_left (Nat.totient_super_multiplicative t k) _

theorem big_prime_factor (ho : Odd n) (hp : Nat.Prime t) (hd : t∣n) (ht : 7≤t) :
    4*n≤n.totient^2 := by
  refine totient_scale ho hd ?_
  rw [Nat.totient_prime hp]
  have : t=t-1+1 := by omega
  nlinarith

theorem totient_odd_four (hn : 7≤n) (ho : Odd n) : 4*n≤n.totient^2 := by
  obtain ⟨p,hp,k,rfl⟩ := Nat.exists_prime_and_dvd (by omega : n≠1)
  by_cases hb : 7≤p
  · exact big_prime_factor ho hp (dvd_mul_right ..) hb
  have he : p=3 ∨ p=5 := by
    have := hp.two_le
    have ⟨a,ha⟩ := (Nat.odd_mul.mp ho).1
    omega
  have hk : k≠1 := fun e => by rw [e,mul_one] at hn;omega
  obtain ⟨q,hq,j,rfl⟩ := Nat.exists_prime_and_dvd hk
  by_cases hc : 7≤q
  · exact big_prime_factor ho hq (dvd_mul_of_dvd_right (dvd_mul_right ..) _) hc
  have hf : q=3 ∨ q=5 := by
    have := hq.two_le
    have ⟨a,ha⟩ := (Nat.odd_mul.mp (Nat.odd_mul.mp ho).2).1
    omega
  apply totient_scale ho (t:=p*q) (by rw [←mul_assoc];exact dvd_mul_right ..)
  rcases he with rfl|rfl <;> rcases hf with rfl|rfl <;> decide

theorem totient_large (hn : 7≤n) : n≤n.totient^2 := by
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨k,rfl⟩ := even_iff_two_dvd.mp he
    rcases Nat.even_or_odd k with h|h
    · rw [Nat.totient_two_mul_of_even h]
      nlinarith [(totient_sq k).1]
    rw [Nat.totient_two_mul_of_odd h]
    by_cases hk : 7≤k
    · have := totient_odd_four hk h
      omega
    obtain ⟨a,ha⟩ := h
    have : k=5 := by omega
    rw [this]
    decide
  exact (totient_sq n).2 ho

theorem totient_large_two (hn : 13≤n) : 2*n≤n.totient^2 := by
  rcases Nat.even_or_odd n with he|ho
  · obtain ⟨k,rfl⟩ := even_iff_two_dvd.mp he
    rcases Nat.even_or_odd k with h|h
    · rw [Nat.totient_two_mul_of_even h]
      nlinarith [totient_large (by omega : 7≤k)]
    rw [Nat.totient_two_mul_of_odd h]
    have := totient_odd_four (by omega) h
    omega
  have := totient_odd_four (by omega) ho
  omega

theorem cap_upper (hd : 3≤d) : cap d≤2*d^2 := by
  have hl := (cap_eligible (by omega : 0<d)).2
  by_cases hh : 13≤cap d
  · nlinarith [totient_large_two hh]
  nlinarith

theorem cap_upper_four (hd : 2≤d) : cap d≤4*d^2 := by
  have hl := (cap_eligible (by omega : 0<d)).2
  have hh := cap_lower (by omega : 0<d)
  nlinarith [totient_large (by omega : 7≤cap d)]

theorem factor_bound (hd : 0<d) (hp : ¬(cap d-1).Prime) :
    (cap d-1).minFac≤2*d := by
  have hd' : 2≤d := by
    by_contra! h
    rw [show d=1 by omega,cap_one] at hp
    exact hp (by decide)
  have h₁ := six_le_cap hd
  have h₂ := Nat.minFac_sq_le_self (by omega) hp
  by_contra! h
  have := Nat.pow_le_pow_left h.le 2
  nlinarith [cap_upper_four hd',show cap d-1<cap d by omega]

end Directions.BandGap.Lift.Drop
