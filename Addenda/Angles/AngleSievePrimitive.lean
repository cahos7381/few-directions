module

public import Addenda.Angles.AngleSieveContent

/-!
# Movement along an integral line with prescribed exact period
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
variable {P Q : Finset ℕ} {n m k h a b t l p q N : ℕ}


variable {ι : Type} {v : ι → ℤ} {f : Form ι}

def primitive (N : ℕ) (z : ι → ℤ) :=
  ∀ J : ℕ,(∀ i,(N:ℤ)∣(J:ℤ)*z i) → N∣J

theorem form_test (z : ι → ℤ)
    (h : ∀ J : ℕ,(N:ℤ)∣f z*J → N∣J) : primitive N z := by
  intro J hh
  choose w hw using hh
  have he : (J:ℤ) • z=(N:ℤ) • w := funext hw
  have ht := congrArg f he
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm (J:ℤ)] at ht
  exact h J ⟨_,ht⟩

theorem primitive_offset (hN : 0<N) (z : ι → ℤ) (hf : f v=1) :
    ∃ k : ℕ,0<k ∧ k≤width N ∧ primitive N (z+(k:ℤ) • v) := by
  obtain ⟨k,hk,hl,hc⟩ := offset hN (f z)
  refine ⟨k,hk,hl,form_test (f:=f) _ ?_⟩
  rw [map_add,map_smul,smul_eq_mul,hf,mul_one]
  exact hc

theorem short_offset (hN : 0<N) (z : ι → ℤ) (hf : f v=1) :
    ∃ k : ℕ,0<k ∧ k^2≤2240*N ∧ primitive N (z+(k:ℤ) • v) := by
  obtain ⟨k,hk,hl,hc⟩ := primitive_offset hN z hf
  exact ⟨k,hk,(Nat.pow_le_pow_left hl 2).trans (width_sq hN),hc⟩

end AngleSieve

end Directions
