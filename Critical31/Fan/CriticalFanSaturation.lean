/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.CriticalFanRatio

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Global equality forces local quotient saturation at every integer index. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

namespace OrderedFan

variable (C : OrderedFan P) {l j' k' : ℤ}

def sector (i : ℤ) := insert (code (C.e i)) ((C.target i).image (C.encode i))

theorem sector_card (i : ℤ) : (C.sector i).card = (C.target i).card + 1 := by
  have he : code (C.e i) ∉ (C.target i).image (C.encode i) := by
    intro hh
    obtain ⟨a,_,ha⟩ := mem_image.mp hh
    exact C.encode_apart i a ha.symm
  rw [sector,card_insert_of_notMem he,card_image_of_injective _ (C.encode_injective i)]

theorem sector_sub (ho : Balanced P 0) (i : ℤ) : C.sector i ⊆ codes P := by
  apply insert_subset
  · obtain ⟨a,ha⟩ := C.live i
    have hp := (radii_pos (C.ne i) ha).ne'
    have hh := code_sub_mem (radii_mem (C.ne i) ha) ho.mem (smul_ne_zero hp (C.ne i))
    rwa [sub_zero,code_smul _ hp] at hh
  exact image_subset_iff.mpr (fun _ hx => ((C.mem_target i).mp hx).1)

theorem sector_inside (i : ℤ) (hz : z ∈ C.sector i) : C.InSector i z := by
  rcases mem_insert.mp hz with rfl|hz
  · exact C.sector_start i
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact ⟨x,1,((C.mem_target i).mp hx).2,zero_le_one,by rw [one_smul];rfl⟩

theorem sector_disjoint (i j : ℤ) (hl : i < j) (hu : j < i+C.s) :
    Disjoint (C.sector i) (C.sector j) :=
  disjoint_left.mpr fun _ hz hw =>
    C.sectors_disjoint i j hl hu (C.sector_inside i hz) (C.sector_inside j hw)

theorem sector_sum (h : Critical P) (ho : Balanced P 0) :
    (∑ i ∈ range C.s, (C.sector i).card) ≤ P.card-1 := by
  let f := fun i : ℕ => C.sector i
  have hd : (↑(range C.s) : Set ℕ).PairwiseDisjoint f := by
    intro i hi j hj he
    have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    rcases he.lt_or_gt with hl|hl
    · exact C.sector_disjoint i j (by omega) (by omega)
    exact (C.sector_disjoint j i (by omega) (by omega)).symm
  have hs : (range C.s).biUnion f ⊆ codes P := by
    intro z hz
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hz
    exact C.sector_sub ho i hi
  have hc := card_le_card hs
  rw [card_biUnion hd,←card_lines] at hc
  exact hc.trans h.count

theorem doubled_sum (ho : Balanced P 0) :
    (∑ i ∈ range C.s, (C.size i + C.size (i+1))) = P.card-1 := by
  have he := sum_range_succ' (fun i : ℕ => C.size i) C.s
  rw [sum_range_succ] at he
  have hz := C.size_period ho 0
  rw [zero_add] at hz
  rw [hz] at he
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_left_inj] at he
  rw [sum_add_distrib,←he,←two_mul,C.count,Nat.add_sub_cancel]
  rfl

theorem equality_at (h : Critical P) (ho : Balanced P 0) (i : ℕ) (hi : i < C.s) :
    (C.target i).card + 1 = C.size i + C.size (i+1) := by
  have hl (j : ℕ) (_ : j ∈ range C.s) :
      C.size j + C.size (j+1) ≤ (C.sector j).card := by
    rw [C.sector_card]
    exact C.size_lower ho j
  have he := le_antisymm (sum_le_sum hl) ((C.sector_sum h ho).trans (C.doubled_sum ho).ge)
  have hh := (sum_eq_sum_iff_of_le hl).mp he i (mem_range.mpr hi)
  rw [C.sector_card] at hh
  exact hh.symm

theorem equality (h : Critical P) (ho : Balanced P 0) (i : ℤ) :
    (C.target i).card + 1 = C.size i + C.size (i+1) := by
  have hs : (0:ℤ) < C.s := by have := C.two;omega
  have hn := Int.emod_nonneg i hs.ne'
  have hl := Int.emod_lt_of_pos i hs
  have hh := C.equality_at h ho (i%C.s).toNat ((Int.toNat_lt hn).mpr hl)
  rw [Int.toNat_of_nonneg hn,Int.emod_def,mul_comm (C.s:ℤ)] at hh
  have h₁ := (C.target_period.int_mul (i/C.s)).sub_eq i
  have h₂ := ((C.size_period ho).int_mul (i/C.s)).sub_eq i
  have h₃ := ((C.size_period ho).int_mul (i/C.s)).sub_eq (i+1)
  simp only [Int.cast_id] at h₁ h₂ h₃
  rwa [h₁,h₂,sub_add_eq_add_sub,h₃] at hh

end OrderedFan

end Directions.Critical
