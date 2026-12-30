/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropPair
/-!
# Primitive traces and torsion in an even cyclotomic field
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Phase Corona
variable {t q : ℕ} {P : Finset ℂ} {x y z w : ℂ} {K : IntermediateField ℚ ℝ} {F : PlaneMap}

def cyclo (w : ℂ) := IntermediateField.adjoin ℚ ({w} : Set ℂ)

theorem mem_cyclo (w : ℂ) : w ∈ cyclo w :=
  IntermediateField.mem_adjoin_simple_self ℚ w

open Polynomial in
/-- For even conductor, every root of unity in the cyclotomic field
already belongs to the generating cyclic group. -/
theorem cyclo_torsion (ht : 0 < t) (he : Even t) (hw : IsPrimitiveRoot w t)
    (hx : x ∈ cyclo w) {m : ℕ} (hm : 0 < m) (hx' : x^m = 1) : x^t = 1 := by
  let L := cyclo w
  let : FiniteDimensional ℚ L :=
    IntermediateField.adjoin.finiteDimensional ((hw.isIntegral ht).tower_top)
  have hdim : Module.finrank ℚ L = t.totient := by
    rw [←natDegree_cyclotomic t ℚ,cyclotomic_eq_minpoly_rat hw ht]
    exact IntermediateField.adjoin.finrank ((hw.isIntegral ht).tower_top)
  let a : L := ⟨w,mem_cyclo w⟩
  let b : L := ⟨x,hx⟩
  have ha : IsPrimitiveRoot a t :=
    IsPrimitiveRoot.of_map_of_injective (f:=L.val) hw L.val.injective
  have hb : 0 < orderOf b := by
    apply orderOf_pos_iff.mpr
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by
      apply L.val.injective
      rw [map_pow,map_one]
      exact hx'⟩
  have hc : 0 < t.lcm (orderOf b) := Nat.lcm_pos ht hb
  have hroot := ha.pow_mul_pow_lcm (IsPrimitiveRoot.orderOf b) ht.ne' hb.ne'
  have hd : (t.lcm (orderOf b)).totient ∣ Module.finrank ℚ L := by
    rw [←natDegree_cyclotomic _ ℚ,cyclotomic_eq_minpoly_rat hroot hc]
    exact minpoly.degree_dvd (hroot.isIntegral hc).tower_top
  rw [hdim] at hd
  have hdv := Nat.dvd_lcm_left t (orderOf b)
  have hl := he.eq_of_totient_eq_totient hdv
    (Nat.dvd_antisymm (Nat.totient_dvd_of_dvd hdv) hd)
  have hx'' : b^t=1 := orderOf_dvd_iff_pow_eq_one.mp (hl.symm ▸ Nat.dvd_lcm_right t (orderOf b))
  simpa only [map_pow,map_one,show L.val b=x by rfl] using congrArg L.val hx''

variable [FiniteDimensional ℚ K]

theorem Full.trace_of_mem (h : Full P K q t F) (hw : IsPrimitiveRoot w t)
    {r : ℝ} (hr : r ∈ K) (he : (r : ℂ) = w+w⁻¹) :
    K = IntermediateField.adjoin ℚ ({r} : Set ℝ) := by
  let L := IntermediateField.adjoin ℚ ({r} : Set ℝ)
  have hl : L ≤ K := IntermediateField.adjoin_simple_le_iff.mpr hr
  let f := IntermediateField.inclusion hl
  let : FiniteDimensional ℚ L := FiniteDimensional.of_injective f.toLinearMap f.injective
  have hd := degree_dvd L (by have := h.large;omega) hw
    ⟨r,IntermediateField.mem_adjoin_simple_self ℚ r,he⟩
  rw [←h.degree] at hd
  have := Nat.le_of_dvd (by have := Module.finrank_pos (R:=ℚ) (M:=L);omega :
      0 < 2*Module.finrank ℚ L) hd
  exact (IntermediateField.eq_of_le_of_finrank_le hl (by omega)).symm

end Directions.BandGap.Lift.Drop
