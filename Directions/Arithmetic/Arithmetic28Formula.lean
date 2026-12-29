module

public import Directions.Arithmetic.Arithmetic28Axes

/-!
# Periodic deficit formula for a specified real number field

The ordinary branch completes the occupied cosets and loses twice the
number of deleted points. The exceptional branch omits two diagonal
products. A finite maximum, not the field degree alone, records the
precise set of available cyclotomic traces.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Arithmetic

variable {K : IntermediateField ℚ ℝ} {h k n r s t : ℕ}

def TwinOrder (h : ℕ) : Prop :=
  Even h ∧ ∃ e, 1<e ∧ Odd e ∧ e∣h

/-- The test 2n+h ≡ r mod 2h with 0 ≤ r ≤ h. -/
def Offset (n h r : ℕ) : Prop := r ≤ h ∧ 2*h ∣ (2*n+h-r)

def Possible (K : IntermediateField ℚ ℝ) (n s : ℕ) : Prop :=
  s=3 ∨ (s=4 ∧ 2∣n) ∨ ∃ h, Admissible K h ∧
    ((4 ≤ s ∧ Offset n h s) ∨ (s=4 ∧ TwinOrder h ∧ Offset n h 2))

theorem offset_iff (hn : 0<n) (hh : 0<h) :
    Offset n h r ↔ ∃ k : ℕ, 0<k ∧ n≤k*h ∧ (2*k-1)*h+r=2*n := by
  constructor
  · rintro ⟨hr,k,hk⟩
    have he : 2*n+h = 2*(k*h)+r := by
      rw [show 2*h*k=2*(k*h) by ring] at hk
      omega
    have hk' : 0<k := by
      by_contra! hx
      rw [show k=0 by omega,zero_mul] at he
      omega
    have hu : h ≤ k*h := by simpa using Nat.mul_le_mul_right h hk'
    refine ⟨k,hk',by omega,?_⟩
    rw [Nat.sub_mul,one_mul,mul_assoc]
    omega
  rintro ⟨k,hk,hi,he⟩
  have hu : h ≤ k*h := by simpa using Nat.mul_le_mul_right h hk
  rw [Nat.sub_mul,one_mul,mul_assoc] at he
  exact ⟨by omega,k,by rw [show 2*h*k=2*(k*h) by ring];omega⟩

theorem offset_add (hd : h∣t) : Offset (n+t) h r ↔ Offset n h r := by
  unfold Offset
  apply and_congr_right
  intro hr
  rw [show 2*(n+t)+h-r=2*n+h-r+2*t by omega]
  exact (Nat.dvd_add_iff_left (mul_dvd_mul_left 2 hd)).symm

variable [FiniteDimensional ℚ K]

theorem Possible.bound (hp : Possible K n s) :
    s ≤ capacity (Module.finrank ℚ K) := by
  have := capacity_six (Module.finrank_pos (R:=ℚ) (M:=K))
  rcases hp with rfl|⟨rfl,_⟩|⟨h,hh,⟨_,ho⟩|⟨rfl,_⟩⟩
  · omega
  · omega
  · exact ho.1.trans hh.bound
  omega

def gains (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (n : ℕ) :=
  (range (capacity (Module.finrank ℚ K)+1)).filter (Possible K n)

def best (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (n : ℕ) :=
  (gains K n).sup id

def fieldMinimum (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (n : ℕ) :=
  2*n - best K n

theorem mem_gains : s∈gains K n ↔ Possible K n s := by
  rw [gains,mem_filter,mem_range]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le h.bound,h⟩⟩

theorem best_possible (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (n : ℕ) :
    Possible K n (best K n) := by
  have hn : (gains K n).Nonempty := ⟨3,mem_gains.mpr (.inl rfl)⟩
  obtain ⟨s,hs,he⟩ := Finset.sup_mem_of_nonempty (f:=id) hn
  unfold best
  rw [←he]
  exact mem_gains.mp hs

theorem Possible.le_best (hp : Possible K n s) : s≤best K n :=
  le_sup (f:=id) (mem_gains.mpr hp)

theorem best_three (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (n : ℕ) :
    3≤best K n := Possible.le_best (.inl rfl)

theorem best_even (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (hn : 2∣n) :
    4≤best K n := Possible.le_best (.inr (.inl ⟨rfl,hn⟩))

/-- Any common multiple of two and the admissible periods works. -/
theorem best_period (ht : 2∣t) (ha : ∀ h, Admissible K h → h∣t) :
    best K (n+t) = best K n := by
  have he : gains K (n+t) = gains K n := by
    ext s
    rw [mem_gains,mem_gains,Possible,Possible,(Nat.dvd_add_iff_left ht).symm]
    apply or_congr_right
    apply or_congr_right
    apply exists_congr
    intro h
    apply and_congr_right
    intro hh
    rw [offset_add (ha h hh),offset_add (ha h hh)]
  rw [best,best,he]

theorem best_factorial (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (n : ℕ) :
    best K (n+(capacity (Module.finrank ℚ K)).factorial) = best K n := by
  have := capacity_six (Module.finrank_pos (R:=ℚ) (M:=K))
  exact best_period (Nat.dvd_factorial (by decide) (by omega))
    (fun _ h => Nat.dvd_factorial (by have := h.1;omega) h.bound)

end Directions.Arithmetic
