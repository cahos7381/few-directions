module

public import Lift30.Local.LocalTraceTight

/-! # Tight horizontal marks form a measurable event invariant under both shifts -/

@[expose] public section
noncomputable section
open Finset Filter Topology MeasureTheory
open scoped Classical

namespace Directions.BandGap.Lift
open Directions.LatticeGap Rank

theorem AxisTail.transport {f g : ℤ → ℝ} (h : AxisTail f) (e : ℤ ≃ ℤ)
    {C : ℤ} (he : ∀ i, |e i-i| ≤ C)
    (hf : ∀ R, ∃ B, ∀ i, f i ≤ R → g (e i) ≤ B) : AxisTail g := by
  apply AxisTail.of_tight
  intro q
  obtain ⟨R,hR⟩ := h.tight (2*q)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hR
  obtain ⟨B,hB⟩ := hf R
  refine ⟨B,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop C.natAbs] with n hn hc
  have hh : ((ranks n).filter fun i => B < g i).card ≤
      ((ranks (2*n)).filter fun i => R < f i).card := by
    refine card_le_card_of_injOn e.symm ?_ e.symm.injective.injOn
    intro i hi
    obtain ⟨hi,hg⟩ := mem_filter.mp hi
    have hu := he (e.symm i)
    rw [Equiv.apply_symm_apply,abs_le] at hu
    have hw := mem_Icc.mp hi
    refine mem_filter.mpr ⟨mem_Icc.mpr (by omega),?_⟩
    apply lt_of_not_ge
    intro hr
    exact hg.not_ge (by simpa using hB _ hr)
  have h₀ := (Nat.mul_le_mul_left (2*q) hh).trans (hM _ (by omega))
  rw [ranks_card] at h₀ ⊢
  rw [mul_assoc] at h₀
  omega

variable {E : Type*} [NormedField E]

theorem AxisTail.affine {V W : ℤ → E} (h : AxisTail (fun i => ‖V i‖))
    (e : ℤ ≃ ℤ) {C : ℤ} (he : ∀ i, |e i-i| ≤ C)
    {a b : E} (hf : ∀ i, W (e i) = a * V i+b) : AxisTail (fun i => ‖W i‖) := by
  refine h.transport e he fun R => ⟨‖a‖*R+‖b‖,?_⟩
  intro i hi
  rw [hf]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) _

theorem axisTail_affine_iff {V W : ℤ → E}
    (e : ℤ ≃ ℤ) {C : ℤ} (he : ∀ i, |e i-i| ≤ C)
    {a b : E} (ha : a ≠ 0) (hf : ∀ i, W (e i) = a * V i+b) :
    AxisTail (fun i => ‖W i‖) ↔ AxisTail (fun i => ‖V i‖) := by
  refine ⟨?_,fun h => h.affine e he hf⟩
  intro h
  refine h.affine e.symm (C:=C) ?_ (a:=a⁻¹) (b:=-(a⁻¹*b)) ?_
  · intro i
    have hx := he (e.symm i)
    rwa [Equiv.apply_symm_apply,abs_sub_comm] at hx
  intro i
  have hx := hf (e.symm i)
  rw [Equiv.apply_symm_apply] at hx
  rw [hx,mul_add,inv_mul_cancel_left₀ ha,add_neg_cancel_right]

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {F : Flow Ω} {V : Ω → ℤ → E}

theorem LocalHorizontal.measurable_tight [BorelSpace E] (h : LocalHorizontal F μ V) :
    MeasurableSet {ω | AxisTail (fun i => ‖V ω i‖)} :=
  measurableSet_axisTail (A:=fun ω i => ‖V ω i‖) (fun i => (h.measurable i).norm)

theorem LocalHorizontal.shift_tight (h : LocalHorizontal F μ V) (t k : ℤ) :
    ∀ᵐ ω ∂μ, AxisTail (fun i => ‖V (F.root ω t k) i‖) ↔ AxisTail (fun i => ‖V ω i‖) := by
  filter_upwards [h.shift t k] with ω hw
  obtain ⟨a,b,ha,hb⟩ := hw
  refine axisTail_affine_iff (F.relabel ω t k) (C:=|t|+|k|) ?_ ha hb
  intro i
  rw [F.relabel_apply]
  have h₁ := abs_le.mp (F.displacement ω t i)
  have hk := abs_le.mp (le_refl |k|)
  rw [abs_le]
  omega

end Directions.BandGap.Lift
