/-
Few Directions Project. Apache-2.0.
-/
module

public import Mixed31.MixedGrowth
public import Toric31.CGShapeIntrinsic

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Intrinsic phase order and unique multiplicative coordinates. -/

namespace ComplexGap

namespace Mixed

open Label IntermediateField
open scoped Pointwise Topology

variable {L : Finset ℂ} {u : ℂ} {d f n m : ℕ} {q : Fin d → ℂ}
  {B : Finset (Grid (d+1))}

open Shape

namespace Coordinates

variable (h : Coordinates L u q f B)
include h

theorem mul_unique {x y : ℂ} {a b : Grid (d+1)} (hx : x^f=1) (hy : y^f=1)
    (he : x*mono (Fin.cons u q) a=y*mono (Fin.cons u q) b) : a=b ∧ x=y := by
  have hp := congrArg (·^f) he
  simp only [mul_pow,hx,hy,one_mul,←h.mono_multiple] at hp
  have hv := h.product_injective hp
  have hf := h.pos
  have hab : a=b := by
    funext i
    have hj := congrFun hv i
    simp only [Pi.smul_apply,nsmul_eq_mul] at hj
    exact mul_left_cancel₀ (by positivity : (f:ℤ)≠0) hj
  subst b
  exact ⟨rfl,mul_right_cancel₀ (h.mono_nonzero a) he⟩

theorem decompose {x : ℂ} (hx : x∈generated L) :
    ∃ a : Grid (d+1),∃ z : ℂ,z^f=1 ∧ x=z*mono (Fin.cons u q) a := by
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with hx|hx
    · obtain ⟨a,_,z,hz,he⟩ := h.cover x hx
      exact ⟨a,z,hz,he⟩
    obtain ⟨a,_,z,hz,he⟩ := h.cover x⁻¹ (Set.mem_inv.mp hx)
    refine ⟨-a,z⁻¹,by rw [inv_pow,hz,inv_one],?_⟩
    have hm : mono (Fin.cons u q) (-a)=(mono (Fin.cons u q) a)⁻¹ := by
      simp [mono,prod_inv_distrib]
    rw [hm,←mul_inv,←he,inv_inv]
  | one => exact ⟨0,1,one_pow _,by simp [mono]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a,z,hz,rfl⟩ := hx
    obtain ⟨b,t,ht,rfl⟩ := hy
    exact ⟨a+b,z*t,by rw [mul_pow,hz,ht,one_mul],by rw [h.product_add,mul_mul_mul_comm]⟩

theorem intrinsic {x : ℂ} : x^f=1 ↔ x∈generated L ∧ torsion x := by
  refine ⟨fun hx => ⟨h.roots x hx,f,h.pos,hx⟩,?_⟩
  rintro ⟨hx,n,hn,he⟩
  obtain ⟨b,z,hz,rfl⟩ := h.decompose hx
  rw [mul_pow,←h.mono_multiple] at he
  have hzn : (z^n)^f=1 := by rw [pow_right_comm,hz,one_pow]
  obtain ⟨hb,_⟩ := h.mul_unique (a:=n • b) (b:=0) hzn (one_pow f)
    (by simpa [mono] using he)
  have hb' : b=0 := by
    funext i
    have he' := congrFun hb i
    simp only [Pi.smul_apply,nsmul_eq_mul,Pi.zero_apply] at he'
    exact (mul_eq_zero.mp he').resolve_left (by positivity)
  rw [hb']
  simpa [mono] using hz

end Coordinates

end Mixed

end ComplexGap

end Directions.Critical
