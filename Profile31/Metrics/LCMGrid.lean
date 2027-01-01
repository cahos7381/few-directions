/-
Few Directions Project. Apache-2.0.
-/
module

public import Profile31.Local.LCBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A scale-invariant grid for bounded complex coordinates. -/

namespace ComplexGap

namespace LocalSize

namespace Grid

variable {m : ℕ} {R x y : ℝ} {z w : ℂ}

def index (m : ℕ) (R x : ℝ) : Fin (4*m+1) :=
  ⟨min ⌊2*((m:ℝ)+x/R)⌋₊ (4*m), Nat.lt_succ_of_le (min_le_right _ _)⟩

theorem range_bounds (h : 0<R) (hx : |x|≤(m:ℝ)*R) :
    0 ≤ 2*((m:ℝ)+x/R) ∧ 2*((m:ℝ)+x/R) ≤ ((4*m:ℕ):ℝ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  have h₀ : -(m:ℝ)≤x/R := (le_div_iff₀ h).mpr (by rwa [neg_mul])
  have h₁ := (div_le_iff₀ h).mpr hu
  push_cast
  constructor <;> linarith

theorem close (h : 0<R) (hx : |x|≤(m:ℝ)*R) (hy : |y|≤(m:ℝ)*R)
    (he : index m R x=index m R y) : |x-y|<R/2 := by
  obtain ⟨hx₁,hx₂⟩ := range_bounds h hx
  obtain ⟨hy₁,hy₂⟩ := range_bounds h hy
  have he' := congrArg Fin.val he
  simp only [index,min_eq_left (Nat.floor_le_of_le hx₂),
    min_eq_left (Nat.floor_le_of_le hy₂)] at he'
  have hz := Nat.lt_floor_add_one (2*((m:ℝ)+x/R))
  have hv := Nat.floor_le hx₁
  rw [he'] at hz hv
  have hd : |x/R-y/R|<(1:ℝ)/2 := by
    rw [abs_lt]
    constructor <;> linarith [Nat.floor_le hy₁,Nat.lt_floor_add_one (2*((m:ℝ)+y/R))]
  rw [←sub_div,abs_div,abs_of_pos h,div_lt_iff₀ h] at hd
  linarith

abbrev Colour (m : ℕ) := Fin (4*m+1) × Fin (4*m+1)

def label (m : ℕ) (R : ℝ) (z : ℂ) : Colour m := (index m R z.re,index m R z.im)

theorem short (h : 0<R) (hz : ‖z‖≤(m:ℝ)*R) (hw : ‖w‖≤(m:ℝ)*R)
    (he : label m R z=label m R w) : ‖z-w‖<R := by
  have hr := close h (z.abs_re_le_norm.trans hz) (w.abs_re_le_norm.trans hw)
    (congrArg Prod.fst he)
  have hi := close h (z.abs_im_le_norm.trans hz) (w.abs_im_le_norm.trans hw)
    (congrArg Prod.snd he)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans_lt
  rw [Complex.sub_re,Complex.sub_im]
  linarith

theorem count (ι : Type*) [Fintype ι] (m : ℕ) :
    Fintype.card (ι → Colour m) = (4*m+1)^(2*Fintype.card ι) := by
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,pow_mul,pow_two]

end Grid

end LocalSize

end ComplexGap

end Directions.Critical
