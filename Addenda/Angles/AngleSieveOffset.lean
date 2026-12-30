module

public import Addenda.Angles.AngleSieveWidth

/-!
# A short integer offset removes every common denominator factor
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
variable {P Q : Finset ℕ} {n m k h a b t l p q N : ℕ}


theorem offset (hN : 0<N) (x : ℤ) :
    ∃ k : ℕ,0<k ∧ k≤width N ∧ ∀ J : ℕ,(N:ℤ) ∣ (x+k)*J → N∣J := by
  let a := (x%(N:ℤ)).toNat
  have hn : (N:ℤ)≠0 := by exact_mod_cast hN.ne'
  have he : (a:ℤ)=x%(N:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hn)
  obtain ⟨t,ht,hb,hc⟩ := window (a:=a) (b:=a+width N) hN le_rfl
  let k := t-a
  have hk : a+k=t := Nat.add_sub_of_le ht.le
  refine ⟨k,by omega,by omega,?_⟩
  intro J h
  have ht' : (t:ℤ)=a+k := by exact_mod_cast hk.symm
  have hs : (N:ℤ) ∣ (x+k)*J-(t:ℤ)*J := by
    refine ⟨x/N*J,?_⟩
    rw [ht',he]
    linear_combination -(J:ℤ)*Int.emod_add_mul_ediv x (N:ℤ)
  have hd := (dvd_sub_right h).mp hs
  exact hc.dvd_of_dvd_mul_left (by exact_mod_cast hd)

end AngleSieve

end Directions
