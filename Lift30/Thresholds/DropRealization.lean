/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropAxes
/-!
# A single coordinate chart for the whole cyclotomic field
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Phase Corona
variable {t : ℕ} {z w : ℂ} {K : IntermediateField ℚ ℝ}

theorem root_mem_cyclo (ht : 0 < t) (hw : IsPrimitiveRoot w t) (hz : z ∈ roots t) :
    z ∈ cyclo w := by
  let : NeZero t := ⟨ht.ne'⟩
  obtain ⟨i,_,rfl⟩ := hw.eq_pow_of_pow_eq_one ((mem_roots ht).mp hz)
  exact (cyclo w).pow_mem (mem_cyclo w) i

theorem chart_of_root (ht : 2 < t) (hw : IsPrimitiveRoot w t)
    (hr : ∃ r∈K, (r:ℂ)=w+w⁻¹) : ∃ F : PlaneMap, ∀ z∈cyclo w, PointOver K (F z) := by
  have h₀ : 0<t := by omega
  have hn := primitive_im ht hw
  have hu := roots_unit h₀ ((mem_roots h₀).mpr hw.pow_eq_one)
  obtain ⟨r,hr,he⟩ := hr
  rw [Complex.inv_eq_conj hu,Complex.add_conj,Complex.ofReal_inj] at he
  have ha : w.re ∈ K := by
    have hm := K.div_mem hr (show (2:ℝ)∈K by norm_num)
    rwa [he,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)] at hm
  let F := changeAxes 1 0 0 w.im⁻¹ 0 0 (by simp [hn])
  refine ⟨F,?_⟩
  intro z hz
  obtain ⟨hz',a,ha',he'⟩ := axes_cyclo hu ha hz
  refine ⟨by simpa [F] using hz',?_⟩
  have hi : (F z).im = a := by
    simp only [F,changeAxes_im,zero_mul,zero_add,add_zero,he']
    field_simp
  rwa [hi]

end Directions.BandGap.Lift.Drop
