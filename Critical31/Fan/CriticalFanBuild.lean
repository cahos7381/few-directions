/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.CriticalFanCount

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Constructing an ordered fan in the original coordinates. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

namespace HalfFan

def cut (P : Finset ℂ) : ℝ :=
  if h : (spokes P).Nonempty then -(spokes P).max' h - 1 else 0

def mark (P : Finset ℂ) (z : ℂ) : ℝ :=
  if z.im = 0 then cut P else -angle z

def marks (P : Finset ℂ) : Finset ℝ := (P.erase 0).image (mark P)

def bearing (P : Finset ℂ) (x : ℝ) : ℂ :=
  if x = cut P then 1 else spoke (-x)

theorem cut_lt (hz : z ∈ P) (hn : z.im ≠ 0) : cut P < -angle z := by
  have hh := mem_spokes hz hn
  have ht : (spokes P).Nonempty := ⟨_,hh⟩
  rw [cut,dite_eq_left ht]
  have := le_max' _ _ hh
  linarith

theorem cut_min (hx : x ∈ marks P) : cut P ≤ x := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  unfold mark
  split
  · exact le_rfl
  exact (cut_lt (mem_erase.mp hz).2 ‹_›).le

theorem bearing_ne (P : Finset ℂ) (x : ℝ) : bearing P x ≠ 0 := by
  unfold bearing
  split
  · exact one_ne_zero
  exact spoke_ne _

theorem bearing_lt (hx : x ∈ marks P) (hl : x < y) :
    0 < det (bearing P x) (bearing P y) := by
  rw [bearing,bearing,ite_eq_right ((cut_min hx).trans_lt hl).ne']
  split
  · simp [det,spoke]
  simpa [det,spoke,sub_pos] using hl

theorem bearing_signed (hz : z ∈ P) (hn : z ≠ 0) :
    ∃ a : ℝ, a ≠ 0 ∧ z = a • bearing P (mark P z) := by
  by_cases h : z.im = 0
  · refine ⟨z.re,fun he => hn (Complex.ext he h),?_⟩
    rw [mark,ite_eq_left h,bearing,ite_eq_left rfl]
    apply Complex.ext <;> simp [h]
  refine ⟨z.im,h,?_⟩
  rw [mark,ite_eq_right h,bearing,ite_eq_right (cut_lt hz h).ne',neg_neg,spoke_angle h]

theorem bearing_live (ho : Balanced P 0) (hx : x ∈ marks P) :
    (radii P (bearing P x)).Nonempty := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨hn,hz⟩ := mem_erase.mp hz
  obtain ⟨a,ha,he⟩ := bearing_signed hz hn
  rcases ha.lt_or_gt with hl|hl
  · rw [←card_pos,←radii_balance ho (bearing_ne _ _),card_pos]
    refine ⟨-a,(mem_radii (neg_ne_zero.mpr (bearing_ne _ _))).mpr ⟨neg_pos.mpr hl,?_⟩⟩
    rw [neg_smul,smul_neg,neg_neg,←he]
    exact hz
  exact ⟨a,(mem_radii (bearing_ne _ _)).mpr ⟨hl,he ▸ hz⟩⟩

def build (ho : Balanced P 0) : HalfFan P where
  s := (marks P).card
  v i := bearing P (value (marks P) i)
  ne _ _ := bearing_ne _ _
  order i j hij hj := bearing_lt (value_mem (hij.trans hj)) (value_lt hij hj)
  live _ hi := bearing_live ho (value_mem hi)
  cover z hz hn := by
    obtain ⟨a,_,he⟩ := bearing_signed hz hn
    have hx : mark P z ∈ marks P := mem_image_of_mem _ (mem_erase.mpr ⟨hn,hz⟩)
    exact ⟨_,idx_lt hx,a,by rw [idx_value hx]; exact he⟩

end HalfFan

/-- An ordered fan in the given coordinates, including the case of two occupied
central lines. The closed upper half-turn begins with the positive real axis
when that axis is occupied. -/
def orderedFan (h : Critical P) (ho : Balanced P 0) : OrderedFan P :=
  (HalfFan.build ho).ordered h ho

theorem ordered_fan_exists (h : Critical P) (ho : Balanced P 0) :
    Nonempty (OrderedFan P) := ⟨h.orderedFan ho⟩

end Directions.Critical
