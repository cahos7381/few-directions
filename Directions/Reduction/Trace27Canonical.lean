module

public import Directions.Reduction.Trace27Right

/-!
# A canonical slice law for arbitrary scalar Borel projections
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

namespace CutKernel

open Filter
open scoped Topology

variable {ρ : Measure (ℝ × ℝ)} {π : ℝ × ℝ → ℝ} {R s : ℝ}

def fiberLaw (R : ℝ) (ρ : Measure (ℝ × ℝ)) (π : ℝ × ℝ → ℝ) (s : ℝ) :=
  law R (rate ρ π s univ) (cuts ρ π s)

instance finite_fiberLaw (R : ℝ) (ρ : Measure (ℝ × ℝ)) (π : ℝ × ℝ → ℝ) (s : ℝ) :
    IsFiniteMeasure (fiberLaw R ρ π s) := by
  unfold fiberLaw
  infer_instance

theorem Normal.evaluate [IsFiniteMeasure ρ] (hn : Normal ρ π s) (hp : Measurable π)
    (hv : Valid R (rate ρ π s univ) (cuts ρ π s)) (X : Set ℝ) (hx : Horizon X) :
    (fiberLaw R ρ π s).real X = rate ρ π s X := by
  have hl (q : ℚ) : (fiberLaw R ρ π s).real (Iic q) = rate ρ π s (Iic q) :=
    law_cdf hv q
  have hm : (fiberLaw R ρ π s).real univ = rate ρ π s univ := law_total hv
  rcases hx with rfl|⟨q,r,rfl⟩|⟨q,rfl⟩|⟨q,rfl⟩
  · exact hm
  · rcases le_or_gt q r with h|h
    · have hi : Iic (q:ℝ) ⊆ Iic (r:ℝ) := Iic_subset_Iic.mpr (by exact_mod_cast h)
      rw [← Iic_sdiff_Iic,measureReal_sdiff hi measurableSet_Iic, hl, hl, Iic_sdiff_Iic]
      change cuts ρ π s r - cuts ρ π s q = _
      rw [hn.split hp h,add_sub_cancel_left]
    · have hi : (r:ℝ) ≤ (q:ℝ) := by exact_mod_cast h.le
      rw [hn.zero hp (middle_mask q r) (by rw [Ioc_eq_empty_of_le hi,preimage_empty,measure_empty]),
        Ioc_eq_empty_of_le hi,measureReal_empty]
  · exact hl q
  · have hd : Disjoint (Iic (q:ℝ)) (Ioi (q:ℝ)) :=
      disjoint_left.mpr fun _ h₁ h₂ => not_lt.mpr h₁ h₂
    have hu : Horizon (Iic (q:ℝ) ∪ Ioi (q:ℝ)) := Or.inl Iic_union_Ioi
    have ha := hn.add hp (lower_mask q) (Or.inr (Or.inr (Or.inr ⟨q,rfl⟩))) hd hu
    apply add_left_cancel (a := rate ρ π s (Iic (q:ℝ)))
    rw [← ha,← hl,← measureReal_union hd measurableSet_Ioi,Iic_union_Ioi,hm]

def FiberData (ρ : Measure (ℝ × ℝ)) (π : ℝ × ℝ → ℝ) (s : ℝ) (μ : Measure ℝ) :=
  ∀ X : Set ℝ, Horizon X → DensityAt (push ρ π X) s (μ.real X)

theorem fiberData_ae [IsFiniteMeasure ρ] (hp : Measurable π)
    (hr : 0 ≤ R) (hb : HorizontalBound ρ R) :
    ∀ᵐ s : ℝ, FiberData ρ π s (fiberLaw R ρ π s) := by
  filter_upwards [normal_ae ρ π,valid_ae hp hr hb] with s hn hv
  intro X hx
  rw [hn.evaluate hp hv X hx]
  exact hn X hx

theorem origin_null_ae [IsFiniteMeasure ρ] (hp : Measurable π)
    (hr : 0 ≤ R) (hb : HorizontalBound ρ R) (h₀ : ∀ᵐ p ∂ρ, p.1 ≠ 0) :
    ∀ᵐ s : ℝ, fiberLaw R ρ π s {0} = 0 := by
  filter_upwards [normal_ae ρ π,valid_ae hp hr hb,near_zero_ae hp h₀] with s hn hv ht
  apply (measureReal_eq_zero_iff (by finiteness)).mp
  apply le_antisymm _ measureReal_nonneg
  by_contra! h
  obtain ⟨n,hi⟩ := ht _ h
  have hm : Horizon (Ioc (-(width n:ℝ)) 0) := by
    simpa using middle_mask (-width n) 0
  have he := hn.evaluate hp hv _ hm
  rw [← he] at hi
  have hw : (0:ℝ) < width n := by exact_mod_cast width_pos n
  exact hi.not_ge (measureReal_mono (singleton_subset_iff.mpr ⟨neg_lt_zero.mpr hw,le_rfl⟩))

end CutKernel

end Trace
end Directions
