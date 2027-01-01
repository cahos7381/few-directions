/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Fan.CriticalFanSaturation

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Shared saturated ratio targets and the positive vector representation of each gap. -/

open Complex
variable {P Q : Finset ℂ} {o p q u v w z : ℂ} {F : PlaneMap}
  {A B D E : Finset ℝ} {x y t s a b c d e : ℝ} {i j k m n r : ℕ}

namespace OrderedFan

variable (C : OrderedFan P) {l j' k' : ℤ}

theorem saturated (h : Critical P) (ho : Balanced P 0) (i : ℤ) :
    Saturated (radii P (C.e i)) (radii P (-C.e (i+1))) (C.target i) :=
  ⟨C.primary ho i,by rw [radii_balance ho (C.ne _)]; exact C.equality h ho i⟩

theorem reflected (h : Critical P) (ho : Balanced P 0) (i : ℤ) :
    Saturated (radii P (-C.e i)) (radii P (C.e (i+1))) (C.target i) :=
  ⟨C.secondary ho i,by rw [radii_balance ho (C.ne _)]; exact C.equality h ho i⟩

theorem sector_representation (h : Critical P) (ho : Balanced P 0) (i : ℤ)
    (hw : code w ∈ codes P) (hl : 0 < det (C.e i) w) (hu : 0 < det w (C.e (i+1))) :
    ∃ a ∈ radii P (C.e i), ∃ b ∈ radii P (-C.e (i+1)),
    ∃ r : ℝ, 0 < r ∧ w = r • (a • C.e i + b • C.e (i+1)) := by
  let x := det w (C.e (i+1)) / det (C.e i) (C.e (i+1))
  let y := det (C.e i) w / det (C.e i) (C.e (i+1))
  have hx : 0 < x := div_pos hu (C.next_det i)
  have hy : 0 < y := div_pos hl (C.next_det i)
  have he : w = x • C.e i + y • C.e (i+1) := decompose _ _ _ (C.next_det i).ne'
  have ht : x/y ∈ C.target i := by
    rw [C.mem_target,C.quotient_code _ _ hy.ne',←he]
    exact ⟨hw,div_pos hx hy⟩
  obtain ⟨a,ha,b,hb,hr⟩ := (C.saturated h ho i).repr ht
  have hp := radii_pos (neg_ne_zero.mpr (C.ne _)) hb
  refine ⟨a,ha,b,hb,y/b,div_pos hy hp,?_⟩
  rw [div_eq_div_iff hy.ne' hp.ne'] at hr
  rw [smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hp.ne',
    show y/b*a=x by rw [div_mul_eq_mul_div,div_eq_iff hp.ne',mul_comm]; exact hr.symm]
  exact he

theorem gaps (h : Critical P) (ho : Balanced P 0) : FanGaps C :=
  ⟨fun i => ⟨_,C.saturated h ho i,C.reflected h ho i⟩,
    fun i _ => C.sector_representation h ho i⟩

end OrderedFan

end Directions.Critical
