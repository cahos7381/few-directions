module

public import Addenda.Angles.AngleSieveHeight

/-!
# A common unit interval bounds the derivative of every pair-sum comparison
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace AngleSieve

open scoped Classical
open AngleGrid AngleRay
variable {ι : Type} {a i j k l : ι} {t : ℤ} {M N J K d u m n b : ℕ}
  {f g : ι → ℝ} {z v w : ι → ℤ}
variable {h H T L : ℕ} {c : ℤ} {φ : Form ι}

def bracket (f : ι → ℝ) (i j k l : ι) (t : ℤ) :=
  |t|≤2 ∧ |1-t|≤2 ∧ f i+f j≤f k+f l+t ∧ f k+f l≤f i+f j+((1-t:ℤ):ℝ)

theorem enclose (hf : normalized a f) (i j k l : ι) :
    ∃ t : ℤ,bracket f i j k l t := by
  let x := f i+f j-f k-f l
  have hb : (-2:ℤ)<⌈x⌉ := by
    rw [Int.lt_ceil]
    norm_num
    dsimp [x]
    linarith [(hf.2 i).1,(hf.2 j).1,(hf.2 k).2,(hf.2 l).2]
  have ht : ⌈x⌉≤(2:ℤ) := by
    rw [Int.ceil_le]
    norm_num
    dsimp [x]
    linarith [(hf.2 i).2,(hf.2 j).2,(hf.2 k).1,(hf.2 l).1]
  refine ⟨⌈x⌉,by rw [abs_le];omega,by rw [abs_le];omega,?_,?_⟩
  · have := Int.le_ceil x
    unfold x at *
    linarith
  have := Int.ceil_lt_add_one x
  push_cast
  unfold x at *
  linarith

theorem bracket.bound (ht : bracket f i j k l t) (hv : weakGrid a f N v) :
    0≤slack N v i j k l t ∧ slack N v i j k l t≤N := by
  have hu := (grid_le hv.1).mp (hv.2.2 i j k l t ht.1 ht.2.2.1)
  have hw := (grid_le hv.1).mp (hv.2.2 k l i j (1-t) ht.2.1 ht.2.2.2)
  refine ⟨hu,?_⟩
  unfold slack rise at *
  linarith

theorem chord_rise (hf : normalized a f) (hz : onGrid a f M z)
    (hv : weakGrid a f N v) (i j k l : ι) :
    |rise (chord M N z v) i j k l|≤(M:ℤ)*N := by
  obtain ⟨t,ht⟩ := enclose hf i j k l
  have ha := ht.bound (N:=M) (v:=z) ⟨hz.1,hz.2.1,relaxed hz.2.2⟩
  have hb := ht.bound hv
  have hu := mul_le_mul_of_nonneg_left ha.2 (show 0≤(N:ℤ) by positivity)
  have hw := mul_le_mul_of_nonneg_left hb.2 (show 0≤(M:ℤ) by positivity)
  have hl := mul_nonneg (show 0≤(N:ℤ) by positivity) ha.1
  have hr := mul_nonneg (show 0≤(M:ℤ) by positivity) hb.1
  rw [chord_margin (t:=t),abs_le]
  constructor <;> linarith

end AngleSieve

end Directions
