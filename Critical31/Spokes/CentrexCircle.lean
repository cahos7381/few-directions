/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexTriple

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-- At least two members in a positive list with prescribed minimum. -/
theorem second_of_two {A : Finset ℝ} (ha : 1 ∈ A) (hl : ∀ u ∈ A, 1 ≤ u)
    (h : 1 < A.card) : ∃ v ∈ A, 1 < v ∧ ∀ u ∈ A, 1 < u → v ≤ u := by
  obtain ⟨v,hv,hr⟩ := exists_idx h
  have he : idx A 1 = 0 := by
    by_contra! he
    obtain ⟨u,hu,lt⟩ := (pos_idx _ _).mp (Nat.pos_of_ne_zero he)
    exact lt.not_ge (hl _ hu)
  refine ⟨v,hv,(idx_iff ha hv).mp (by omega),?_⟩
  intro u hu hy
  have := idx_incr ha hy
  exact le_of_not_gt fun h' => by have := idx_incr hu h'; omega

namespace IndexedSpokes

variable (C : IndexedSpokes)

theorem periodic (n : ℕ) (i : ℤ) : C.A (i + n*C.s) = C.A i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, ←add_assoc, C.period, ih]

theorem d_period (i : ℤ) : C.d (i + C.s) = C.d i := by
  simp only [d, C.period]

theorem d_cover (i j : ℤ) : ∃ k : ℕ, C.d (i+k) = C.d j := by
  let n := (i-j).toNat
  have hs : (1:ℤ) ≤ C.s := by have := C.two; omega
  have hn : 0 ≤ (n:ℤ) := Int.natCast_nonneg _
  have hp : (n:ℤ) ≤ n*C.s := le_mul_of_one_le_right hn hs
  have hg : i ≤ j + n*C.s := by unfold n at *; omega
  refine ⟨(j + n*C.s - i).toNat,?_⟩
  rw [Int.toNat_of_nonneg (by omega), add_sub_cancel, d, C.periodic]
  rfl

theorem mixed_start (hd : ∃ i : ℤ, 1 < C.d i) (hu : ∃ j : ℤ, C.d j = 1) :
    ∃ i : ℤ, 1 < C.d i ∧ C.d (i+1) = 1 := by
  obtain ⟨i,hi⟩ := hd
  obtain ⟨j,hj⟩ := hu
  by_contra! h
  obtain ⟨k,hk⟩ := C.d_cover i j
  have hr (n : ℕ) : 1 < C.d (i+n) := by
    induction n with
    | zero => simpa using hi
    | succ n ih =>
      rw [Nat.cast_succ,←add_assoc]
      have := h (i+n) ih
      have := C.d_pos (i+n+1)
      omega
  exact (hr k).ne' (hk.trans hj)

theorem weight_le {k : ℕ} (h : ∀ i : ℤ, C.d i ≤ k) : C.weight ≤ C.s*k := by
  calc
    C.weight ≤ ∑ _i ∈ range C.s, k := sum_le_sum fun _ _ => h _
    _ = C.s*k := by simp

end IndexedSpokes

end Directions.Critical
