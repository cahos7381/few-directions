/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.CriticalFanSector

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! The projective quotient coordinate attached to an open fan sector. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

namespace OrderedFan

variable (C : OrderedFan P) {l j' k' : ℤ}

def encode (i : ℤ) (x : ℝ) := code (x • C.e i + C.e (i+1))

theorem encoded_ne (i : ℤ) (x : ℝ) : x • C.e i + C.e (i+1) ≠ 0 := by
  intro hz
  have hh := congrArg (det (C.e i)) hz
  rw [det_add_right,det_smul_right,det_self,mul_zero,zero_add] at hh
  exact (C.next_det i).ne' (hh.trans (by simp [det]))

theorem encode_injective (i : ℤ) : Function.Injective (C.encode i) := by
  intro a b he
  have hh := (code_eq_iff_det (C.encoded_ne i a) (C.encoded_ne i b)).mp he
  rw [det_add_left,det_add_right,det_add_right,det_smul_left,det_smul_left,det_smul_right,
    det_smul_right,det_self,det_self,det_swap (C.e i)] at hh
  apply mul_right_cancel₀ (C.next_det i).ne'
  linarith

theorem encode_apart (i : ℤ) (x : ℝ) : code (C.e i) ≠ C.encode i x := by
  intro he
  have hh := (code_eq_iff_det (C.ne i) (C.encoded_ne i x)).mp he
  rw [det_add_right,det_smul_right,det_self,mul_zero,zero_add] at hh
  exact (C.next_det i).ne' hh

theorem quotient_code (i : ℤ) (a : ℝ) (hb : b ≠ 0) :
    C.encode i (a/b) = code (a • C.e i + b • C.e (i+1)) := by
  rw [encode,←code_smul _ hb,smul_add,smul_smul,mul_div_cancel₀ _ hb]

def target (i : ℤ) :=
  ((codes P).preimage (C.encode i) (C.encode_injective i).injOn).filter (0 < ·)

theorem mem_target (i : ℤ) : x ∈ C.target i ↔ C.encode i x ∈ codes P ∧ 0 < x := by
  rw [target,mem_filter,mem_preimage]

theorem target_period : Function.Periodic C.target C.s := by
  intro i
  ext x
  rw [C.mem_target,C.mem_target,encode,encode,show i+(C.s:ℤ)+1 = i+1+C.s by omega,C.turn,
    C.turn,smul_neg,←neg_add,code_neg]

theorem negative_live (ho : Balanced P 0) (i : ℤ) :
    (radii P (-C.e i)).Nonempty := by
  rw [←card_pos,radii_balance ho (C.ne i),card_pos]
  exact C.live i

theorem primary (ho : Balanced P 0) (i : ℤ) :
    Ratios (radii P (C.e i)) (radii P (-C.e (i+1))) (C.target i) := by
  have hn := neg_ne_zero.mpr (C.ne (i+1))
  refine ⟨C.live i,C.negative_live ho (i+1),fun _ => radii_pos (C.ne i),fun _ => radii_pos hn,?_⟩
  intro a ha b hb
  have hp := radii_pos (C.ne _) ha
  have hq := radii_pos hn hb
  rw [C.mem_target,C.quotient_code _ _ hq.ne']
  have he : a • C.e i + b • C.e (i+1) ≠ 0 := by
    have hh := smul_ne_zero hq.ne' (C.encoded_ne i (a/b))
    rwa [smul_add,smul_smul,mul_div_cancel₀ _ hq.ne'] at hh
  have hl : a • C.e i ≠ b • -C.e (i+1) := sub_ne_zero.mp (by rw [smul_neg,sub_neg_eq_add];exact he)
  have hc := code_sub_mem (radii_mem (C.ne _) ha) (radii_mem hn hb) hl
  rw [smul_neg,sub_neg_eq_add] at hc
  exact ⟨hc,div_pos hp hq⟩

theorem secondary (ho : Balanced P 0) (i : ℤ) :
    Ratios (radii P (-C.e i)) (radii P (C.e (i+1))) (C.target i) := by
  have hh := C.primary ho (i+C.s)
  rwa [C.target_period i,C.turn,show i+(C.s:ℤ)+1 = i+1+C.s by omega,C.turn,neg_neg] at hh

def size (i : ℤ) := (radii P (C.e i)).card

theorem size_period (ho : Balanced P 0) : Function.Periodic C.size C.s := by
  intro i
  rw [size,size,C.turn,radii_balance ho (C.ne _)]

theorem size_lower (ho : Balanced P 0) (i : ℤ) :
    C.size i + C.size (i+1) ≤ (C.target i).card + 1 := by
  have hh := (C.primary ho i).card
  rw [radii_balance ho (C.ne _)] at hh
  exact hh

end OrderedFan

end Directions.Critical
