module

public import Directions.Conic.SpinScale

/-!
# The quotient of consecutive root labels generates the polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid Phase
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}

def jump (F : PlaneMap) (a b : ℝ) := ((label F b/label F a : ℂˣ) : ℂ)

theorem Scale.primitive (f : Scale h Q F a b) : IsPrimitiveRoot (jump F a b) h := by
  obtain ⟨A,hA⟩ := exists_lift (P:=roots h) (fun _ hx => roots_unit f.pos hx)
  have hg := group_roots f.pos hA
  have hs : label F a∈A := mem_coords.mp (by rw [hA];exact f.label_root (at_iff.mp f.fst).1)
  have ht : label F b∈A := mem_coords.mp (by rw [hA];exact f.label_root (at_iff.mp f.snd).1)
  have hq : jump F a b∈roots h := by
    rw [←hA]; exact mem_coords.mpr (hg.div_mem ht hs)
  refine ⟨(mem_roots f.pos).mp hq,?_⟩
  intro j hj
  have hd (v) (hv : v∈A) : (defect A v).card=0 := by
    rw [card_eq_zero]
    ext x
    simp only [defect,mem_filter,notMem_empty,iff_false,not_and,not_not]
    exact hg.div_mem hv
  have hw : Wide A (label F a) (label F b) := by
    rw [Wide,hg.mul_self,hd _ hs,hd _ ht]
    have := card_pos.mpr hg.nonempty
    omega
  have hf := hw.track.drift f.reg (hA.trans f.eq.symm).subset
    (by rw [hA];exact fun _ hx => roots_unit f.pos hx) f.fst f.snd
  have hp := hw.track.sweep hf (R:=fun v => (v : ℂ)^j=1) (by simp) (by
    intro v hv
    change (jump F a b * (v : ℂ))^j=1
    rw [mul_pow,hj,hv,one_mul])
  let z := cexp (2*Real.pi*Complex.I/h)
  have hprim : IsPrimitiveRoot z h := isPrimitiveRoot_exp _ f.pos.ne'
  have hz : z∈coords A := by rw [hA,mem_roots f.pos];exact hprim.pow_eq_one
  obtain ⟨v,hv,he⟩ := mem_image.mp hz
  exact hprim.dvd_of_pow_eq_one j (he ▸ hp v (by simpa using div_mem_div hv hg.one_mem))

end Turn

end Directions
