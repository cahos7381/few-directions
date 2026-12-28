module

public import Directions.Reduction.Trace27Extend

/-!
# Atomlessness on the central line follows from median balance
-/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace Directions
namespace Trace

open Slab

variable {ρ : Measure (ℝ × ℝ)} {γ Λ : Measure ℝ} {s b l x : ℝ}

theorem positive_halves [IsFiniteMeasure γ]
    (hz : γ {0} = 0) (hp : γ ({0} : Set ℝ)ᶜ ≠ 0) (hm : MinAtZero γ) :
    0 < γ.real (Ioi 0) ∧ 0 < γ.real (Iio 0) := by
  have h := median_balance hz hm
  unfold mass at h
  rw [measureReal_restrict_apply_univ,measureReal_restrict_apply_univ] at h
  rw [h,and_self]
  by_contra! he
  have h₁ : γ.real (Iio 0) = 0 := le_antisymm he measureReal_nonneg
  have h₂ := h.trans h₁
  have ht : ({0} : Set ℝ)ᶜ ⊆ Iio 0 ∪ Ioi 0 := fun _ hx => lt_or_gt_of_ne hx
  exact hp (measure_mono_null ht (measure_union_null
    ((measureReal_eq_zero_iff).mp h₁) ((measureReal_eq_zero_iff).mp h₂)))

theorem screen_no_atom [IsFiniteMeasure γ]
    (hs : WindowScreen {γ}) (hz : γ {0} = 0)
    (hp : γ ({0} : Set ℝ)ᶜ ≠ 0) (hm : MinAtZero γ) : NullSingletonClass γ := by
  obtain ⟨hplus,hminus⟩ := positive_halves hz hp hm
  let m := min (γ.real (Ioi 0)) (γ.real (Iio 0))
  have hmin : 0 < m := lt_min hplus hminus
  constructor
  intro x
  by_cases h : x = 0
  · exact h ▸ hz
  let δ := |x|/2
  have hd : 0 < δ := half_pos (abs_pos.mpr h)
  by_contra hn
  have hx : 0 < γ.real {x} := ENNReal.toReal_pos hn (by finiteness)
  let ε := γ.real {x} * m / 3
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨q,hq⟩ := exists_nat_gt (mass γ ^ 2 / ε)
  have hq' : 0 < (q:ℝ) := (div_nonneg (sq_nonneg _) he.le).trans_lt hq
  have h₁ : mass γ ^ 2 / q < ε :=
    (div_lt_iff₀ hq').mpr (by rw [mul_comm]; exact (div_lt_iff₀ he).mp hq)
  obtain ⟨B,hb,hu⟩ := hs δ m hd hmin q (by exact_mod_cast hq')
  obtain ⟨t,ht,hw,h₂⟩ := rational_small hd he (show 0 ≤ B * mass γ ^ 2 by positivity)
  have ha : AwayMass γ δ m (x-t) x := by
    rcases lt_or_gt_of_ne h with hn|hn
    · refine Or.inl ⟨0,?_,min_le_left _ _⟩
      unfold δ
      rw [abs_of_neg hn]
      linarith
    · refine Or.inr ⟨0,?_,(min_le_right _ _).trans (measureReal_mono Iio_subset_Iic_self)⟩
      unfold δ at hw ⊢
      rw [abs_of_pos hn] at hw ⊢
      linarith
  have h₃ := hu γ (mem_singleton γ) (x-t) x (by linarith) ha
  have h₄ := mul_le_mul_of_nonneg_right
    (measureReal_mono (μ := γ) (show {x} ⊆ Ioc (x-t) x by
      rw [singleton_subset_iff]; exact ⟨by linarith,le_rfl⟩)) hmin.le
  unfold ε at he h₁ h₂
  linarith only [h₁,h₂,h₃,h₄,he]

theorem ordinary_no_atom [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] [IsFiniteMeasure γ]
    (hs : PlaneScreen ρ Λ) (hl : DensityAt Λ s l) (ha : OrdinarySlice ρ s b γ)
    (hz : γ {0} = 0) (hp : γ ({0} : Set ℝ)ᶜ ≠ 0) (hm : MinAtZero γ) :
    NullSingletonClass γ := by
  have h₀ : OrdinaryFamily ρ Λ l {γ} := by
    rintro μ rfl
    exact ⟨inferInstance,s,b,l,ha,hl,le_rfl⟩
  exact screen_no_atom (screen_of_plane hs h₀) hz hp hm

theorem punctured_contradiction {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → Measure ℝ}
    [IsFiniteMeasure ρ] [IsFiniteMeasure Λ] {R C M : ℝ} {S : Set (Measure ℝ)}
    (hs : TestedBox S R C) (hw : PlaneScreen ρ Λ) (ho : OrdinaryFamily ρ Λ M S)
    (h : CutAverages P Z γ) (hr : OrdinaryRows P Z S l)
    (hv : ObservationBound ρ Λ) (hl : DensityAt Λ s l)
    (ha : AwayTrace ρ s b γ) (hz : γ {0} = 0) (hp : γ ({0} : Set ℝ)ᶜ ≠ 0)
    (hd : 0 < radius γ) (hm : MinAtZero γ) (he : l ≤ 3 / 2 * radius γ) :
    False := by
  obtain ⟨hf,ht⟩ := across_origin hv hw hl ha hz hp
  have hn := ordinary_no_atom hw hl ht hz hp hm
  exact plane_contradiction hs hw ho h hr hd hm he

end Trace
end Directions
