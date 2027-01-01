/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.ToricBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric

open Label Shape
open scoped Pointwise

variable {d n m f : ℕ} {L : Finset ℂ} {g q : Fin d → ℂ}
variable {B : Finset (Grid d)} {x : ℂ}
variable {d' f' : ℕ} {q' : Fin d' → ℂ} {B' : Finset (Grid d')}

/-- Extension of the exponent assignment from the given generator set to its group. -/
theorem Coordinates.power (h : Coordinates L q f B) (hx : x ∈ generated L) :
    ∃ b : Grid d, x^f = (mono q b)^f := by
  have hu (y : ℂ) (hy : y∈L) : ∃ b : Grid d, y^f = (mono q b)^f := by
    obtain ⟨a,_,τ,hτ,rfl⟩ := h.cover y hy
    exact ⟨a,by rw [mul_pow,hτ,one_mul]⟩
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    rcases hy with hy|hy
    · exact hu y hy
    obtain ⟨b,hb⟩ := hu _ (Set.mem_inv.mp hy)
    exact ⟨-b,by rw [Basis.mono_neg,inv_pow,←hb,inv_pow,inv_inv]⟩
  | one => exact ⟨0,by rw [Basis.mono_zero]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨a,ha⟩ := hy
    obtain ⟨b,hb⟩ := hz
    exact ⟨a+b,by rw [mono_add h.independent,mul_pow,mul_pow,ha,hb]⟩

theorem Coordinates.torsion (h : Coordinates L q f B) (hx : x ∈ generated L)
    (hn : 0<n) (ht : x^n=1) : x^f=1 := by
  obtain ⟨b,hb⟩ := h.power hx
  have he : (mono q b)^(f*n)=(mono q 0)^(f*n) := by
    rw [pow_mul,←hb,←pow_mul,mul_comm,pow_mul,ht,Basis.mono_zero,one_pow,one_pow]
  rw [hb,Basis.unique h.independent (Nat.mul_pos h.pos hn) he,Basis.mono_zero,one_pow]

theorem Coordinates.order_dvd (h : Coordinates L q f B) (h' : Coordinates L q' f' B') :
    f ∣ f' := by
  have hw := Complex.isPrimitiveRoot_exp f h.pos.ne'
  exact (hw.pow_eq_one_iff_dvd f').mp (h'.torsion (h.roots _ hw.pow_eq_one) h.pos hw.pow_eq_one)

theorem Coordinates.order_eq (h : Coordinates L q f B) (h' : Coordinates L q' f' B') :
    f = f' := Nat.dvd_antisymm (h.order_dvd h') (h'.order_dvd h)

theorem Coordinates.power_in (h : Coordinates L q f B) (hx : x ∈ L) {b : Grid d}
    (he : x^f=(mono q b)^f) : b∈B := by
  obtain ⟨a,ha,τ,hτ,rfl⟩ := h.cover x hx
  rw [mul_pow,hτ,one_mul] at he
  exact Basis.unique h.independent h.pos he ▸ ha

end Toric

end ComplexGap


end Directions.Critical
