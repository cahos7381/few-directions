module

public import Addenda.Angles.AngleSieveDensity

/-!
# Locating a reduced residue in a prescribed interval
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
variable {P Q : Finset ℕ} {n m k h a b t l p q N : ℕ}


theorem grow (hP : primes P) (hl : a+2*4^P.card≤b) :
    (sift P a).card<(sift P b).card := by
  have hw : (a:ℝ)+2*4^P.card≤b := by exact_mod_cast hl
  rw [show (4:ℝ)=2^2 by norm_num,←pow_mul,Nat.mul_comm,pow_mul,pow_two] at hw
  obtain ⟨hd,h₀,_⟩ := density_range hP
  have hm := mul_le_mul_of_nonneg_right hw h₀
  have hv := mul_le_mul_of_nonneg_left hd (show 0≤(2:ℝ)^P.card by positivity)
  have ha := (abs_le.mp (estimate hP a)).2
  have hb := (abs_le.mp (estimate hP b)).1
  have hh : ((sift P a).card:ℝ)<(sift P b).card := by linarith
  exact_mod_cast hh

theorem window (hN : 0<N) (hl : a+2*4^N.primeFactors.card≤b) :
    ∃ t,a<t ∧ t≤b ∧ N.Coprime t := by
  have hp : primes N.primeFactors := fun _ h => (Nat.mem_primeFactors.mp h).1
  obtain ⟨t,ht,hn⟩ := not_subset.mp
    (show ¬sift N.primeFactors b⊆sift N.primeFactors a from
      fun hs => (grow hp hl).not_ge (card_le_card hs))
  obtain ⟨h₁,h₂,h₃⟩ := mem_sift.mp ht
  have hl' : a<t := lt_of_not_ge fun h => hn (mem_sift.mpr ⟨h₁,h,h₃⟩)
  exact ⟨t,hl',h₂,Nat.coprime_of_dvd fun p hp hd => h₃ p (Nat.mem_primeFactors.mpr
    ⟨hp,hd,hN.ne'⟩)⟩

end AngleSieve

end Directions
