/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Repeated.SmallList
public import Atlas31.Repeated.SmallForms
public import Critical31.Fan.FanEnd

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

namespace IndexedSpokes

variable (C : IndexedSpokes)

/-- Coordinates are taken in the frame of the first two primitive vectors. -/
def readMap (i : ℤ) : PlaneMap :=
  (changeAxes (C.p i).re (C.p (i+1)).re (C.p i).im (C.p (i+1)).im 0 0
    (by rw [mul_comm (C.p (i+1)).re];exact (C.adj_pos i).ne')).symm

theorem read_iff (i : ℤ) (z w : ℂ) :
    C.readMap i z = w ↔ z = w.re • C.p i + w.im • C.p (i+1) := by
  rw [readMap,AffineEquiv.symm_apply_eq]
  apply iff_of_eq
  congr 1
  apply Complex.ext <;> simp <;> ring

theorem read_zero (i : ℤ) : C.readMap i 0 = 0 := by rw [C.read_iff];simp

theorem read_first (i : ℤ) : C.readMap i (C.p i) = 1 := by rw [C.read_iff];simp

theorem read_second (i : ℤ) : C.readMap i (C.p (i+1)) = I := by rw [C.read_iff];simp

theorem read_mul (i : ℤ) (a : ℝ) (x : ℂ) :
    C.readMap i (a • x) = a • C.readMap i x := by
  rw [affine_linear,affine_linear _ x,map_smul,C.read_zero,add_zero,add_zero]

theorem read_neg (i : ℤ) (x : ℂ) : C.readMap i (-x) = -C.readMap i x := by
  rw [affine_linear,affine_linear _ x,map_neg,C.read_zero,add_zero,add_zero]

def listed (q : ℝ) (i : ℤ) : List (List ℂ) :=
  (List.range C.s).map fun k : ℕ =>
    powerRow q (C.d (i+k)) (C.readMap i (C.p (i+k)))

theorem listed_mem (q : ℝ) (i : ℤ) (z : ℂ) :
    z ∈ (C.listed q i).flatten ↔ ∃ k : ℕ, k < C.s ∧
      ∃ h : ℕ, h < C.d (i+k) ∧ C.readMap i (q^h • C.p (i+k)) = z := by
  rw [listed,List.mem_flatten]
  constructor
  · rintro ⟨R,hR,hz⟩
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hR
    obtain ⟨h,hh,hz⟩ := List.mem_map.mp hz
    exact ⟨k,List.mem_range.mp hk,h,List.mem_range.mp hh,by rw [C.read_mul];exact hz⟩
  rintro ⟨k,hk,h,hh,hz⟩
  rw [C.read_mul] at hz
  exact ⟨_,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩,
    List.mem_map.mpr ⟨h,List.mem_range.mpr hh,hz⟩⟩

theorem reduce_half (i j : ℤ) :
    ∃ k : ℕ, k < C.s ∧ C.A j = C.A (i+k) ∧
      (C.p j = C.p (i+k) ∨ C.p j = -C.p (i+k)) := by
  have hs := C.two
  let k := ((j-i) % C.s).toNat
  have hp : 0 < (C.s:ℤ) := by omega
  have h₀ := Int.emod_nonneg (j-i) hp.ne'
  have h₁ := Int.emod_lt_of_pos (j-i) hp
  refine ⟨k,by unfold k;omega,?_⟩
  let H (t : ℤ) : Prop :=
    C.A t = C.A (i+k) ∧ (C.p t = C.p (i+k) ∨ C.p t = -C.p (i+k))
  have shift (t : ℤ) : H (t+C.s) ↔ H t := by
    unfold H
    rw [C.period,C.turn,neg_inj,neg_eq_iff_eq_neg,or_comm]
  have step (n : ℤ) : H (i+k+n*C.s) := by
    induction n using Int.induction_on with
    | zero => simp [H]
    | succ n ih =>
      rw [add_mul,one_mul,←add_assoc,shift]
      exact ih
    | pred n ih =>
      apply (shift _).mp
      rw [sub_mul,one_mul,add_assoc,sub_add_cancel]
      exact ih
  have hj : j=i+k+(j-i)/C.s*C.s := by
    rw [mul_comm ((j-i)/C.s)]
    have := Int.emod_add_mul_ediv (j-i) C.s
    unfold k
    omega
  exact show H j by rw [hj];exact step _

end IndexedSpokes

end Directions.Critical
