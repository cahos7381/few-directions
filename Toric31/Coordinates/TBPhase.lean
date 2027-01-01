/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.ToricCoordinates

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Basis

open Label Shape
open scoped Pointwise

variable {d n m f : ℕ} {L : Finset ℂ} {g q : Fin d → ℂ}

theorem inv_mem {x : ℂ} (hx : x ∈ generated L) : x⁻¹ ∈ generated L := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    apply Submonoid.subset_closure
    rcases hx with hx|hx
    · exact .inr (Set.inv_mem_inv.mpr hx)
    exact .inl (Set.mem_inv.mp hx)
  | one => rw [inv_one]; exact one_mem _
  | mul x y _ _ hx hy => rw [mul_inv]; exact mul_mem hx hy

theorem zpow_mem {x : ℂ} (hx : x ∈ generated L) (e : ℤ) :
    x^e ∈ generated L := by
  cases e with
  | ofNat n => simpa using pow_mem hx n
  | negSucc n => rw [zpow_negSucc]; exact inv_mem (pow_mem hx _)

/-- The common phases in the generated group form a complete group of roots. -/
theorem phases (L : Finset ℂ) (hm : 0<m) :
    ∃ f : ℕ, 0<f ∧ (∀ x : ℂ, x^f=1 → x ∈ generated L) ∧
      ∀ x ∈ generated L, x^m=1 → x^f=1 := by
  let ω := Complex.exp (2*Real.pi*Complex.I/m)
  have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m hm.ne'
  have hn : ω ≠ 0 := Complex.exp_ne_zero _
  have hex : ∃ a : ℕ, 0<a ∧ ω^a ∈ generated L :=
    ⟨m,hm,by rw [hω.pow_eq_one];exact one_mem _⟩
  let a := Nat.find hex
  obtain ⟨ha,hp⟩ : 0<a ∧ ω^a ∈ generated L := Nat.find_spec hex
  have hdiv (n : ℕ) (ht : ω^n ∈ generated L) : a ∣ n := by
    have hi : ω^(n%a) ∈ generated L := by
      have hd : ω^(a*(n/a)) ∈ generated L := by
        rw [pow_mul]
        exact pow_mem hp _
      convert mul_mem ht (inv_mem hd) using 1
      conv_rhs => lhs; rw [←Nat.mod_add_div n a,pow_add]
      rw [mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hn),mul_one]
    apply Nat.dvd_of_mod_eq_zero
    by_contra! h
    exact (Nat.not_le_of_lt (Nat.mod_lt n ha)) (Nat.find_min' hex ⟨by omega,hi⟩)
  have had := hdiv m (by rw [hω.pow_eq_one];exact one_mem _)
  obtain ⟨f,hf⟩ := had
  have hfp : 0<f := Nat.pos_of_ne_zero fun he => by rw [he,mul_zero] at hf;omega
  refine ⟨f,hfp,Shape.all_phases hfp (hω.pow hm hf) hp,?_⟩
  intro x hx hx'
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨i,_,rfl⟩ := hω.eq_pow_of_pow_eq_one hx'
  obtain ⟨j,rfl⟩ := hdiv i hx
  rw [←pow_mul,mul_right_comm,←hf,pow_mul,hω.pow_eq_one,one_pow]

end Toric.Basis

end ComplexGap


end Directions.Critical
