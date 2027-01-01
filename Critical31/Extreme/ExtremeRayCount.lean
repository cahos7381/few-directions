/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Extreme.ExtremeRayInput
public import Critical31.Spokes.CentrexAsymm

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The weight outside an initial ray, and the constraints from two
successive exterior singletons. -/

namespace IndexedSpokes

variable (C : IndexedSpokes) {i j : ℤ}

theorem initial_weight (i : ℤ) :
    C.weight = (∑ k ∈ range (C.s-1), C.d (i+1+k)) + C.d i := by
  let f (j : ℤ) (k : ℕ) := C.d (j+k)
  let w (j : ℤ) := ∑ k ∈ range C.s, f j k
  have step (j : ℤ) : w (j+1) = w j := by
    have h := (sum_range_succ' (f j) C.s).symm.trans (sum_range_succ (f j) C.s)
    have he (k : ℕ) : f j (k+1) = f (j+1) k := by
      unfold f
      rw [show j+((k+1:ℕ):ℤ) = j+1+k by omega]
    simp_rw [he] at h
    rw [show f j C.s = f j 0 by simp [f,C.d_period]] at h
    exact Nat.add_right_cancel h
  have general (j : ℤ) : C.weight = w j := by
    induction j using Int.induction_on with
    | zero => simp [w,f,weight]
    | succ n ih => exact ih.trans (step n).symm
    | pred n ih => exact ih.trans (by simpa using step (-(n:ℤ)-1))
  have hs := C.two
  rw [general i]
  change ∑ k ∈ range C.s, C.d (i+k) = _
  rw [show C.s = C.s-1+1 by omega,sum_range_succ',Nat.cast_zero,add_zero]
  simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  congr 1
  exact sum_congr rfl fun k _ => by rw [show i+((k:ℤ)+1) = i+1+k by omega]

theorem exterior_count (hs : 3 ≤ C.s) (hx : C.weight ≤ C.d i+2) :
    C.s = 3 ∧ C.d (i+1) = 1 ∧ C.d (i+2) = 1 := by
  have he := C.initial_weight i
  have hh : C.s-1 ≤ ∑ k ∈ range (C.s-1), C.d (i+1+k) :=
    calc
      _ = ∑ _k ∈ range (C.s-1), (1:ℕ) := by simp
      _ ≤ _ := sum_le_sum fun _ _ => C.d_pos _
  have h : C.s = 3 := by omega
  refine ⟨h,?_⟩
  rw [show C.s-1 = 2 by omega,sum_range_succ,sum_range_succ,sum_range_zero,
    Nat.cast_zero,add_zero,Nat.cast_one,show i+1+1=i+2 by omega] at he
  have := C.d_pos (i+1)
  have := C.d_pos (i+2)
  omega

namespace ParallelRow

variable {C}

theorem base (h : C.ParallelRow i) (hl : i < j) (hu : j < i+C.s) :
    det (C.p i) (C.p j) = det (C.p i) (C.p (i+1)) := by
  simpa using h _ hl hu 1 (C.one _)

theorem singleton (h : C.ParallelRow i) (hl : i < j) (hu : j < i+C.s) :
    C.A j = {1} := by
  refine eq_of_subset_of_card_le (fun a ha => mem_singleton.mpr ?_) ?_
  · have he := h _ hl hu a ha
    rw [det_smul_right,h.base hl hu] at he
    exact mul_right_cancel₀ (C.adj_pos i).ne' (he.trans (one_mul _).symm)
  rw [card_singleton]
  exact C.d_pos _

theorem single (h : C.ParallelRow i) (hl : i < j) (hu : j < i+C.s) : C.d j = 1 := by
  rw [d,h.singleton hl hu,card_singleton]

theorem weight (h : C.ParallelRow i) : C.weight = C.d i+(C.s-1) := by
  rw [C.initial_weight i,add_comm]
  congr 1
  calc
    _ = ∑ _k ∈ range (C.s-1), (1:ℕ) := sum_congr rfl fun k hk =>
      h.single (by omega) (by have := mem_range.mp hk;omega)
    _ = _ := by simp

end ParallelRow

end IndexedSpokes

end Directions.Critical
