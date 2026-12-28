module

public import Directions.Conic.CompassStrip

/-!
# Reading a short list in a symmetric band
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Shapes

open scoped Classical Pointwise
open Wiring Turn Phase
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}


def Wing (c g : ℂ) (r : ℕ) (z : ℂ) := z=c*g^r ∨ z=c*conj (g^r)

namespace Band
variable (o : Band A c g k)
include o

theorem mem_wing (hr : r≤k) (h : Wing c g r z) : z∈A := by
  rcases h with rfl|rfl
  · exact o.pos r hr
  exact o.neg r hr

theorem of_wing (hr : r≤k) (h : Wing c g r z) (hh : Near A c z) : High g k r := by
  apply o.high hh (o.mem_wing hr h) hr
  rcases h with rfl|rfl <;> simp only [mul_div_cancel_left₀ _ o.nz,conj_re]

end Band
namespace Wraps
variable (o : Wraps A c g k)
include o

theorem three (hk : 1≤k) (h : Near A s t)
    (hs : s=c ∨ Wing c g 1 s) (ht : t=c ∨ Wing c g 1 t) :
    High g k 1 ∨ Low g k := by
  have h₁ : s∈A := hs.elim (fun e => e.symm ▸ o.mid) (o.mem_wing hk)
  have h₂ : t∈A := ht.elim (fun e => e.symm ▸ o.mid) (o.mem_wing hk)
  rcases hs with rfl|hs
  · exact .inl (o.of_wing hk (ht.resolve_left h.1.symm) h)
  rcases ht with rfl|ht
  · exact .inl (o.of_wing hk hs (h.reverse o.unit h₁ h₂))
  right
  rw [←o.minimum hk]
  have hr := h.reverse o.unit h₁ h₂
  unfold Wing at hs ht
  rw [pow_one] at hs ht
  rcases hs with rfl|rfl <;> rcases ht with rfl|rfl
  · exact (h.1 rfl).elim
  · exact h
  · exact hr
  exact (h.1 rfl).elim

end Wraps

end Turn.Shapes

end Directions
