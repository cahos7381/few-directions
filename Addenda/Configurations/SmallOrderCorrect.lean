module

public import Addenda.Configurations.SmallOrderScan

/-!
# Equivalence of the small scan and the full exact-order tests
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.SmallOrders

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging Turn.Frequency
variable {n m i j k l h N J M d b r : ℕ} {A B C : Finset ℕ} {P Q : Finset ℂ}
  {F : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {ι κ : Type} {a : ι} {c : κ} {f g : ι → ℝ} {y : κ → ℝ}
  {z w : ι → ℤ} {v : κ → ℤ} {e : ι ≃ κ}
variable {p q : Fin n} {x : Fin n → ℝ} {u : Fin n → ℤ}

theorem test_hit (hn : 5≤n) (ht : d∈tests n {J | Realized n m k J}) :
    ∃ e∈divisors n m k,e∣d := by
  have hd := (test_bounds ht).1
  have he : Realized n m k (d*probe n) := (mem_filter.mp ht).2
  obtain ⟨e,hw,hv⟩ := divisor_hit hn he ((tiny_lt (by omega : 0<n)).trans_le (probe_large hd))
  obtain ⟨hl,hu⟩ := test_bounds (divisor_test hn hw)
  exact ⟨e,hw,(probe_dvd hl hu).mp hv⟩

theorem basic_scan (hn : 5≤n) : basicSteps n m k=basic n {J | Realized n m k J} := by
  ext d
  constructor
  · intro hd
    obtain ⟨ha,hb⟩ := mem_filter.mp hd
    have ht := divisor_test hn ha
    refine mem_filter.mpr ⟨ht,fun e he hv => ?_⟩
    obtain ⟨r,hr,hw⟩ := test_hit hn he
    exact Nat.dvd_antisymm hv ((hb r hr (dvd_trans hw hv)) ▸ hw)
  intro hd
  obtain ⟨ha,hb⟩ := mem_filter.mp hd
  obtain ⟨e,he,hv⟩ := test_hit hn ha
  exact mem_filter.mpr ⟨(hb e (divisor_test hn he) hv) ▸ he,
    fun _ hr => hb _ (divisor_test hn hr)⟩

theorem small_cycle_eq (hn : 5≤n) : smallCycle n m k=checkCycle n m k := by
  rw [smallCycle,checkCycle,basic_scan hn,check_basic hn]

theorem scan_unbounded (hn : 5≤n) :
    unbounded n m k=true ↔ {J | Realized n m k J}.Infinite := by
  rw [unbounded,decide_eq_true_eq,Set.infinite_iff_exists_gt]
  constructor
  · rintro ⟨d,hd⟩ b
    have ht := divisor_test hn hd
    have hp := (test_bounds ht).1
    let q := max (b+1) (primitiveBound n)
    have hh : q≤q*d := Nat.le_mul_of_pos_right _ hp
    have hr := ((mem_tests (data_pattern hn) (by omega)).mp ht).2.2
    exact ⟨_,hr (q*d) ((le_max_right ..).trans hh) (dvd_mul_left ..),(le_max_left ..).trans hh⟩
  intro h
  obtain ⟨J,hJ,ht⟩ := h (tinyCost n)
  obtain ⟨d,hd,_⟩ := divisor_hit hn hJ ht
  exact ⟨d,hd⟩

theorem scan_equiv (hn : 5≤n) : unbounded n m k=checkInfinite n m k := by
  exact Bool.eq_iff_iff.mpr ((scan_unbounded hn).trans (check_infinite hn).symm)

end Turn.SmallOrders

end Directions
