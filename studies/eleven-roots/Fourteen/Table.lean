/-
Few Directions Project. Apache-2.0.
-/
module

public import Fourteen.Finite

/-!
# The five modular overlap checks
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Fourteen.Packing

set_option Elab.async false
set_option maxHeartbeats 50000000
set_option maxRecDepth 6000

theorem check_one : checkAll 1 = true := by decide +kernel
theorem check_two : checkAll 2 = true := by decide +kernel
theorem check_three : checkAll 3 = true := by decide +kernel
theorem check_four : checkAll 4 = true := by decide +kernel

theorem checked (j : Fin 5) : checkAll j = true := by
  fin_cases j
  · exact check_zero
  · exact check_one
  · exact check_two
  · exact check_three
  · exact check_four

theorem finite_test (i j : Fin 5) (r : Fin 4) (hr : r ≠ 0)
    {x y z : ℕ} (hx : x ∈ labels j) (hy : y ∈ labels j) (hz : z ∈ labels j)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hs : 10 ≤ score i (pin i r) (rev (pin i r)) (mate i r) (shadow (nums j) x y z)) :
    i=j ∧ ok (pin i r) (mate i r) x y z = true := by
  have hx' (k : ℕ) : k ∈ labels j → k ∈ nums j := by rw [← nums_ok,List.mem_toFinset]; exact id
  have hi : i ∈ ([0,1,2,3,4] : List (Fin 5)) := by fin_cases i <;> decide
  have hr' : r ∈ ([1,2,3] : List (Fin 4)) := by fin_cases r <;> first | decide | exact (hr rfl).elim
  have h := checked j
  simp only [checkAll,List.all_eq_true] at h
  simpa [scrutinize,hxy,hxz,hyz,not_lt.mpr hs] using
    h x (hx' x hx) y (hx' y hy) z (hx' z hz) i hi r hr'

end Fourteen.Packing
