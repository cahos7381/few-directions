/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropRealization
/-!
# The common real field of every primitive step
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Phase Corona
variable {t : ℕ} {w v : ℂ} {K : IntermediateField ℚ ℝ}

def realCyclo (w : ℂ) := IntermediateField.adjoin ℚ ({2*w.re} : Set ℝ)

theorem trace_mem (ht : 0<t) (hw : IsPrimitiveRoot w t) :
    ∃ r∈realCyclo w, (r:ℂ)=w+w⁻¹ := by
  refine ⟨2*w.re,IntermediateField.mem_adjoin_simple_self ℚ _,?_⟩
  rw [Complex.inv_eq_conj (roots_unit ht ((mem_roots ht).mpr hw.pow_eq_one)),Complex.add_conj]

theorem realCyclo_le (ha : Admissible K t) (hw : IsPrimitiveRoot w t) : realCyclo w ≤ K := by
  obtain ⟨_,_,_,h⟩ := ha.axes
  have h₀ : 0<t := by have := ha.1;omega
  exact IntermediateField.adjoin_simple_le_iff.mpr
    (K.mul_mem (by norm_num) (h _ ((mem_roots h₀).mpr hw.pow_eq_one)).1)

theorem realCyclo_eq (ht : 4 ≤ t) (hw : IsPrimitiveRoot w t) (hv : IsPrimitiveRoot v t) :
    realCyclo w = realCyclo v := by
  have h₀ : 0<t := by omega
  exact le_antisymm (realCyclo_le ⟨ht,v,hv,trace_mem h₀ hv⟩ hw)
    (realCyclo_le ⟨ht,w,hw,trace_mem h₀ hw⟩ hv)

theorem cyclo_eq (ht : 0<t) (hw : IsPrimitiveRoot w t) (hv : IsPrimitiveRoot v t) :
    cyclo w = cyclo v := by
  exact le_antisymm
    (IntermediateField.adjoin_simple_le_iff.mpr
      (root_mem_cyclo ht hv ((mem_roots ht).mpr hw.pow_eq_one)))
    (IntermediateField.adjoin_simple_le_iff.mpr
      (root_mem_cyclo ht hw ((mem_roots ht).mpr hv.pow_eq_one)))

theorem realCyclo_degree (ht : 4 ≤ t) (hw : IsPrimitiveRoot w t) :
    FiniteDimensional ℚ (realCyclo w) ∧ 2*Module.finrank ℚ (realCyclo w) = t.totient := by
  obtain ⟨L,hL,ha,he⟩ := least_trace_field ht
  let f := IntermediateField.inclusion (realCyclo_le ha hw)
  let : FiniteDimensional ℚ (realCyclo w) := FiniteDimensional.of_injective f.toLinearMap f.injective
  have h₀ : 0<t := by omega
  have hd := degree_dvd (realCyclo w) h₀ hw (trace_mem h₀ hw)
  have hl := Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=realCyclo w);omega) hd
  have hk := LinearMap.finrank_le_finrank_of_injective (f:=f.toLinearMap) f.injective
  exact ⟨inferInstance,by omega⟩

end Directions.BandGap.Lift.Drop
