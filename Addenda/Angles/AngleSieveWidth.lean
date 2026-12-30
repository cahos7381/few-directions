module

public import Addenda.Angles.AngleSieveInterval

/-!
# An explicit square-root bound for the reduced-residue window
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
variable {P Q : Finset ℕ} {n m k h a b t l p q N : ℕ}


def small := (range 16).filter Nat.Prime

theorem small_bound (h : P⊆small) : 16^P.card≤560*∏ p∈P,p := by
  have hv : 16^small.card≤560*∏ p∈small,p := by decide
  have ht : ∏ p∈small\P,p ≤ 16^(small\P).card := by
    simpa only [prod_const] using (prod_le_prod (s:=small\P) (f:=fun p => p) (g:=fun _ => 16)
      (fun p hp => (mem_range.mp (mem_filter.mp (mem_sdiff.mp hp).1).1).le))
  apply Nat.le_of_mul_le_mul_left _ (show 0<16^(small\P).card by positivity)
  rw [←pow_add,card_sdiff_add_card_eq_card h]
  apply hv.trans
  rw [←prod_sdiff (f:=fun p => p) h]
  have hh := Nat.mul_le_mul ht (le_refl (560*(∏ p∈P,p)))
  linarith

theorem factor_bound (hP : primes P) : 16^P.card ≤ 560*∏ p∈P,p := by
  let Q := P.filter (fun p => p<16)
  let T := P.filter (fun p => ¬p<16)
  have hq : Q⊆small := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr h₂,hP _ h₁⟩
  have ht : 16^T.card ≤ ∏ p∈T,p := by
    simpa only [prod_const] using (prod_le_prod (s:=T) (f:=fun _ => 16) (g:=fun p => p)
      (fun p hp => le_of_not_gt (mem_filter.mp hp).2))
  have hc : Q.card+T.card=P.card := card_filter_add_card_filter_not (fun p => p<16)
  have hm : (∏ p∈Q,p)*(∏ p∈T,p)=∏ p∈P,p :=
    prod_filter_mul_prod_filter_not P (fun p => p<16) id
  rw [←hc,pow_add,←hm,←mul_assoc]
  exact Nat.mul_le_mul (small_bound hq) ht

def width (N : ℕ) := 2*4^N.primeFactors.card

theorem width_sq (hN : 0<N) : width N^2≤2240*N := by
  have hp : primes N.primeFactors := fun _ h => (Nat.mem_primeFactors.mp h).1
  have hb := (factor_bound hp).trans
    (Nat.mul_le_mul_left 560 (Nat.le_of_dvd hN (Nat.prod_primeFactors_dvd N)))
  rw [width,mul_pow,←pow_mul,Nat.mul_comm _ 2,pow_mul]
  change 4*16^N.primeFactors.card≤2240*N
  omega

end AngleSieve

end Directions
